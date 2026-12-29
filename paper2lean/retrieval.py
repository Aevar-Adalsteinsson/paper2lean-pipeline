"""Stage 2: Cross-library prerequisite search, BM25+ Mathlib/local indexing, and definition grounding.

Search order for any cited background theorem absent from Mathlib4:
  1. Primary library (Mathlib4 / Core Lean via local JSON/JSON.GZ index, `.lean` tree, or LeanExplore)
  2. Strictly at most 2 secondary Lean 4 libraries (e.g., ATLAS, PaperLib, local paths, LeanExplore)
  3. If no clean high-confidence hit is found -> inject an upstream `PREREQUISITE` node into the
     DAG to formalize from scratch (zero unproved @[megatheorem] axioms).
"""

from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import gzip
import json
import math
import os
from pathlib import Path
import re

from .config import PipelineConfig
from .ingest import _sanitize_lean_name, topological_sort
from .lean_syntax import is_valid_lean_ident
from .models import LibraryHit, NodeKind, NodeStatus, PaperDAG, PaperNode

_LEAN_DECL_RE = re.compile(
    r"(?:^|\n)\s*(?P<attrs>(?:@\[[^\]]*\]\s*)*)(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*)"
    r"(?P<kw>theorem|lemma|def|structure|abbrev|class|inductive|axiom)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?P<sig>[^\n]*)"
)
_TO_ADDITIVE_ALIAS_RE = re.compile(
    r"\bto_additive\b(?:\s*\([^)]*\))*\s+(?P<alias>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)"
)
_TO_ADDITIVE_SKIP_TOKENS: frozenset[str] = frozenset(
    {"attr", "existing", "relevant_arg", "reorder", "dont_translate", "self", "none"}
)
_SCOPE_LINE_RE = re.compile(
    r"^\s*(?P<cmd>namespace|section|end)\b(?:\s+(?P<ident>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*))?"
)
_DEF_DECL_KEYWORDS: frozenset[str] = frozenset({"def", "structure", "abbrev", "class", "inductive"})
_INDEXABLE_DECL_KEYWORDS: frozenset[str] = frozenset(
    {"theorem", "lemma", "def", "structure", "abbrev", "class", "inductive"}
)
_MIN_DEF_GROUNDING_SCORE = 0.60
_CITE_PREFIX_RE = re.compile(r"^(?:bg|thm|lem|prop|def|cor|ref|eq|sec|cit):", re.IGNORECASE)
_DIRTY_DECL_RE = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe)\b")
_MIN_ACCEPT_SCORE = 0.75
_MAX_SECONDARY_LIBRARIES = 2


def _tokenize(text: str) -> set[str]:
    """Split snake_case, camelCase, ALLCAPS acronyms, and punctuation into lowercase tokens."""
    norm = _CITE_PREFIX_RE.sub("", text.strip())
    norm = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1 \2", norm)
    norm = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", norm)
    return {t for t in re.split(r"[^A-Za-z0-9]+", norm.lower()) if len(t) >= 2}


def _tokenize_list(text: str) -> list[str]:
    """Return lowercase token list (preserving term frequency for BM25+)."""
    norm = _CITE_PREFIX_RE.sub("", text.strip())
    norm = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1 \2", norm)
    norm = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", norm)
    return [t for t in re.split(r"[^A-Za-z0-9]+", norm.lower()) if len(t) >= 2]


def _score_overlap(q_tokens: set[str], d_tokens: set[str]) -> float:
    if not q_tokens or not d_tokens:
        return 0.0
    common = len(q_tokens & d_tokens)
    recall = common / len(q_tokens)
    precision = common / len(d_tokens)
    if len(q_tokens) == 1:
        return round(min(1.0, 0.50 * recall + 0.50 * precision), 3)
    return round(min(1.0, 0.85 * recall + 0.15 * precision), 3)


def _path_stem_clean(p: Path) -> str:
    name_l = p.name.lower()
    if name_l.endswith(".json.gz"):
        return p.name[:-8]
    return p.stem


_FAST_COMMENT_TOKEN_RE = re.compile(r"/-|-/|--[^\n]*")


def _fast_strip_comments_for_index(raw: str) -> str:
    """C-speed nested `/- ... -/` and `-- ...` comment stripper for bulk library indexing
    (50x faster than character-by-character lexing across Mathlib's 6,500+ `.lean` files)."""
    if "/-" not in raw and "--" not in raw:
        return raw
    out: list[str] = []
    depth = 0
    pos = 0
    for m in _FAST_COMMENT_TOKEN_RE.finditer(raw):
        tok = m.group(0)
        if depth == 0:
            if tok == "/-":
                out.append(raw[pos : m.start()])
                depth = 1
                pos = m.end()
            elif tok.startswith("--"):
                out.append(raw[pos : m.start()])
                pos = m.end()
        else:
            if tok == "/-":
                depth += 1
            elif tok == "-/":
                depth -= 1
                if depth == 0:
                    # Preserve newline count so line offsets stay aligned
                    out.append("\n" * raw.count("\n", pos, m.end()))
                    pos = m.end()
    if depth == 0:
        out.append(raw[pos:])
    return "".join(out)


def _infer_module_name(lean_file: Path, root: Path, module_prefix: str = "") -> str:
    rel_parts = lean_file.relative_to(root).with_suffix("").parts
    if not rel_parts or not all(is_valid_lean_ident(part) for part in rel_parts):
        return ""
    if module_prefix and rel_parts[0] != module_prefix:
        return ".".join((module_prefix, *rel_parts))
    return ".".join(rel_parts)


def _extract_declarations_with_namespaces(
    cleaned: str,
    lean_file: Path,
    library_root: str,
    module_name: str,
) -> list[dict]:
    """Extract top-level non-private Lean declarations with fully-qualified `namespace` prefixes."""
    # Precompute active namespace prefix at each line start (O(L) single pass)
    lines = cleaned.splitlines(keepends=True)
    line_offsets: list[int] = []
    ns_at_line: list[tuple[str, ...]] = []
    scope_stack: list[tuple[str, list[str]]] = []
    cur_ns: list[str] = []
    offset = 0

    for ln in lines:
        line_offsets.append(offset)
        ns_at_line.append(tuple(cur_ns))
        offset += len(ln)
        sm = _SCOPE_LINE_RE.match(ln)
        if not sm:
            continue
        cmd = sm.group("cmd")
        ident = sm.group("ident") or ""
        if cmd == "namespace" and ident:
            parts = ident.split(".")
            scope_stack.append(("namespace", parts))
            cur_ns.extend(parts)
        elif cmd == "section":
            scope_stack.append(("section", ident.split(".") if ident else []))
        elif cmd == "end":
            if not scope_stack:
                continue
            if not ident:
                kind, parts = scope_stack.pop()
                if kind == "namespace" and parts:
                    del cur_ns[-len(parts) :]
            else:
                want = ident.split(".")
                # Pop matching namespace/section suffix from top of stack
                for idx in range(len(scope_stack) - 1, -1, -1):
                    kind, parts = scope_stack[idx]
                    if parts == want or (parts and parts[-len(want) :] == want):
                        # Unwind any unclosed inner scopes up to idx
                        while len(scope_stack) > idx:
                            p_kind, p_parts = scope_stack.pop()
                            if p_kind == "namespace" and p_parts:
                                del cur_ns[-len(p_parts) :]
                        break

    import bisect

    entries: list[dict] = []
    matches = list(_LEAN_DECL_RE.finditer(cleaned))
    for idx, m in enumerate(matches):
        kw = m.group("kw")
        if kw == "axiom":
            continue
        mods = m.group("mods") or ""
        if re.search(r"\bprivate\b", mods):
            continue
        raw_name = m.group("name")
        decl_pos = m.start("kw")
        line_idx = max(0, bisect.bisect_right(line_offsets, decl_pos) - 1)
        active_ns = ns_at_line[line_idx] if line_idx < len(ns_at_line) else ()
        if raw_name.startswith("_root_."):
            full_name = raw_name[len("_root_.") :]
        else:
            full_name = ".".join((*active_ns, raw_name)) if active_ns else raw_name

        sig = m.group("sig").strip()
        if len(sig) > 220:
            sig = sig[:220].rstrip()
        block_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        decl_block = cleaned[m.start() : min(block_end, m.start() + 4000)]
        axioms_clean = not bool(_DIRTY_DECL_RE.search(decl_block))
        entries.append(
            {
                "name": full_name,
                "kind": kw,
                "signature": sig,
                "module_name": module_name,
                "source_ref": str(lean_file),
                "library_root": library_root,
                "axioms_clean": axioms_clean,
            }
        )
        # Also index explicit `@[to_additive <alias>]` additive duals (e.g. `Finset.sum_nonneg`)
        attrs_txt = m.group("attrs") or ""
        if "to_additive" in attrs_txt:
            for am in _TO_ADDITIVE_ALIAS_RE.finditer(attrs_txt):
                raw_alias = am.group("alias")
                if raw_alias.lower() in _TO_ADDITIVE_SKIP_TOKENS:
                    continue
                if raw_alias.startswith("_root_."):
                    full_alias = raw_alias[len("_root_.") :]
                else:
                    full_alias = ".".join((*active_ns, raw_alias)) if active_ns else raw_alias
                if full_alias != full_name:
                    entries.append(
                        {
                            "name": full_alias,
                            "kind": kw,
                            "signature": sig,
                            "module_name": module_name,
                            "source_ref": str(lean_file),
                            "library_root": library_root,
                            "axioms_clean": axioms_clean,
                        }
                    )
    return entries


def build_lean_library_index(
    root: Path,
    library_name: str = "mathlib",
    output_path: Path | None = None,
    max_files: int | None = None,
) -> list[dict]:
    """Scan a Lean 4 library tree (e.g. `.lake/packages/mathlib` or a local package) and build a
    namespace-aware declaration index, optionally writing `.json` or `.json.gz` to `output_path`."""
    root_res = root.resolve()
    if not root_res.is_dir():
        raise FileNotFoundError(f"Lean library directory does not exist: {root}")

    # Detect standard `<pkg>/Mathlib` layout so `module_name` always starts with `Mathlib.`
    scan_root = root_res
    module_prefix = ""
    if root_res.name == "Mathlib":
        module_prefix = "Mathlib"
    elif (root_res / "Mathlib").is_dir() and library_name.lower() == "mathlib":
        scan_root = root_res / "Mathlib"
        module_prefix = "Mathlib"

    resolved_root_str = str(root_res)
    lean_files: list[Path] = []
    stack: list[str] = [str(scan_root)]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                entries_dir = sorted(it, key=lambda e: e.name)
        except OSError:
            continue
        for entry in entries_dir:
            name_l = entry.name.lower()
            try:
                if entry.is_symlink():
                    continue
                if entry.is_dir(follow_symlinks=False):
                    if name_l in {".lake", ".git", "lake-packages", "node_modules"}:
                        continue
                    stack.append(entry.path)
                elif entry.is_file(follow_symlinks=False) and name_l.endswith(".lean"):
                    if cur == str(root_res) and name_l == "lakefile.lean":
                        continue
                    lean_files.append(Path(entry.path))
            except OSError:
                continue

    lean_files.sort()
    if max_files is not None and max_files > 0:
        lean_files = lean_files[:max_files]

    def _index_one_file(lean_file: Path) -> list[dict]:
        mod_name = _infer_module_name(lean_file, scan_root, module_prefix=module_prefix)
        try:
            raw = lean_file.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            return []
        cleaned = _fast_strip_comments_for_index(raw)
        return _extract_declarations_with_namespaces(
            cleaned,
            lean_file=lean_file,
            library_root=resolved_root_str,
            module_name=mod_name,
        )

    all_entries: list[dict] = []
    if len(lean_files) >= 32:
        max_w = min(len(lean_files), max(2, os.cpu_count() or 2), 8)
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            for file_entries in pool.map(_index_one_file, lean_files):
                all_entries.extend(file_entries)
    else:
        for lean_file in lean_files:
            all_entries.extend(_index_one_file(lean_file))

    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(all_entries, separators=(",", ":"))
        if output_path.name.lower().endswith(".gz"):
            with gzip.open(output_path, "wt", encoding="utf-8", compresslevel=6) as gz:
                gz.write(payload)
        else:
            output_path.write_text(payload + "\n", encoding="utf-8")

    return all_entries


@dataclass
class _IndexedDoc:
    name: str
    kind: str
    signature: str
    source_ref: str
    axioms_clean: bool
    library_root: str
    module_name: str
    tokens_set: frozenset[str]
    name_tokens_set: frozenset[str]
    tf: dict[str, int]
    doc_len: int
    name_lower: str
    short_name_lower: str


class LocalLibraryIndex:
    """In-memory inverted index with BM25+ ranking + exact-name boost over Lean declarations."""

    def __init__(self, entries: list[dict]) -> None:
        self.docs: list[_IndexedDoc] = []
        self.postings: dict[str, list[int]] = defaultdict(list)
        total_len = 0

        for entry in entries:
            if not isinstance(entry, dict) or not entry.get("name"):
                continue
            name = str(entry["name"])
            kind = str(entry.get("kind", "")).strip().lower()
            sig = str(entry.get("signature", ""))
            doc_str = str(entry.get("doc", ""))
            blob = f"{name} {sig} {doc_str}"
            tok_list = _tokenize_list(blob)
            if not tok_list:
                continue
            tf: dict[str, int] = {}
            for tok in tok_list:
                tf[tok] = tf.get(tok, 0) + 1
            # Weight declaration name tokens 2x in term frequency so name matches beat signature noise
            name_toks = _tokenize_list(name)
            for tok in name_toks:
                tf[tok] = tf.get(tok, 0) + 1

            doc_id = len(self.docs)
            doc_len = sum(tf.values())
            total_len += doc_len
            name_l = name.lower()
            short_l = name_l.rsplit(".", 1)[-1]
            self.docs.append(
                _IndexedDoc(
                    name=name,
                    kind=kind,
                    signature=sig,
                    source_ref=str(entry.get("source_ref", "")),
                    axioms_clean=bool(entry.get("axioms_clean", True)),
                    library_root=str(entry.get("library_root", "")),
                    module_name=str(entry.get("module_name", "")),
                    tokens_set=frozenset(tf.keys()),
                    name_tokens_set=frozenset(name_toks),
                    tf=tf,
                    doc_len=doc_len,
                    name_lower=name_l,
                    short_name_lower=short_l,
                )
            )
            for tok in tf:
                self.postings[tok].append(doc_id)

        self.num_docs = len(self.docs)
        self.avg_dl = (total_len / self.num_docs) if self.num_docs > 0 else 1.0

    def search(
        self,
        query: str,
        library_name: str,
        default_source_ref: str = "",
        allowed_kinds: frozenset[str] | None = None,
        limit: int = 5,
    ) -> list[LibraryHit]:
        q_tokens = _tokenize(query)
        if not q_tokens or self.num_docs == 0:
            return []

        clean_q = _CITE_PREFIX_RE.sub("", query.strip()).strip().lower()
        cand_ids: set[int] = set()
        for tok in q_tokens:
            ids = self.postings.get(tok)
            if ids:
                cand_ids.update(ids)
        if not cand_ids:
            return []

        use_bm25 = self.num_docs >= 10
        k1 = 1.2
        b = 0.75
        delta = 0.5
        n_docs = self.num_docs
        avg_dl = self.avg_dl

        # Precompute IDF for query tokens
        idf_map: dict[str, float] = {}
        if use_bm25:
            for tok in q_tokens:
                df = len(self.postings.get(tok, ()))
                idf_map[tok] = math.log(1.0 + (n_docs - df + 0.5) / (df + 0.5))

        scored: list[tuple[bool, int, float, float, LibraryHit]] = []
        for doc_id in cand_ids:
            doc = self.docs[doc_id]
            if allowed_kinds is not None and doc.kind and doc.kind not in allowed_kinds:
                continue

            overlap = _score_overlap(q_tokens, set(doc.tokens_set))
            name_overlap = _score_overlap(q_tokens, set(doc.name_tokens_set)) if doc.name_tokens_set else 0.0
            exact_tier = 0
            if clean_q and (doc.name_lower == clean_q or doc.short_name_lower == clean_q):
                exact_tier = 2
            elif clean_q and len(clean_q) >= 4 and clean_q in doc.name_lower:
                exact_tier = 1

            bm25_raw = 0.0
            if use_bm25:
                denom_base = k1 * (1.0 - b + b * (doc.doc_len / avg_dl))
                for tok in q_tokens:
                    f = doc.tf.get(tok, 0)
                    if f > 0:
                        bm25_raw += idf_map[tok] * (((f * (k1 + 1.0)) / (f + denom_base)) + delta)
                bm25_norm = bm25_raw / (bm25_raw + 3.0)
                exact_boost = 0.25 if exact_tier == 2 else (0.10 if exact_tier == 1 else 0.0)
                base_overlap = max(overlap, name_overlap)
                score = round(
                    min(1.0, max(base_overlap, 0.55 * base_overlap + 0.45 * bm25_norm + exact_boost)),
                    3,
                )
            else:
                score = round(min(1.0, max(overlap, name_overlap)), 3)
                if exact_tier == 2:
                    score = round(min(1.0, max(score, 0.95)), 3)

            if score >= 0.45:
                hit = LibraryHit(
                    library=library_name,
                    declaration_name=doc.name,
                    signature=doc.signature,
                    source_ref=doc.source_ref or default_source_ref,
                    score=score,
                    axioms_clean=doc.axioms_clean,
                    library_root=doc.library_root,
                    module_name=doc.module_name,
                )
                scored.append((doc.axioms_clean, exact_tier, bm25_raw, score, hit))

        scored.sort(key=lambda t: (t[0], t[1], t[3], t[2]), reverse=True)
        return [item[4] for item in scored[:limit]]


_INDEX_CACHE: dict[tuple[str, int, int], LocalLibraryIndex] = {}


def _load_or_build_local_index(
    root: Path,
    library_name: str,
    audit_log: list[str] | None = None,
) -> LocalLibraryIndex | None:
    if not root.exists():
        if audit_log is not None:
            audit_log.append(f"Warning: configured library path `{root}` ({library_name}) does not exist.")
        return None

    try:
        resolved = root.resolve()
    except OSError as exc:
        if audit_log is not None:
            audit_log.append(f"Warning: cannot resolve library path `{root}`: {exc}")
        return None

    name_l = resolved.name.lower()
    if resolved.is_file() and name_l.endswith((".json", ".json.gz")):
        try:
            st = resolved.stat()
            cache_key = (str(resolved), st.st_mtime_ns, st.st_size)
            cached = _INDEX_CACHE.get(cache_key)
            if cached is not None:
                return cached
            if name_l.endswith(".gz"):
                with gzip.open(resolved, "rt", encoding="utf-8") as gz:
                    entries = json.load(gz)
            else:
                entries = json.loads(resolved.read_text(encoding="utf-8"))
            if not isinstance(entries, list):
                raise ValueError("JSON library index must be a list of declaration objects")
        except (OSError, json.JSONDecodeError, ValueError, EOFError) as exc:
            if audit_log is not None:
                audit_log.append(f"Warning: failed to load library index {root}: {exc}")
            return None
        idx = LocalLibraryIndex(entries)
        if len(_INDEX_CACHE) >= 8:
            _INDEX_CACHE.clear()
        _INDEX_CACHE[cache_key] = idx
        return idx

    if resolved.is_dir():
        try:
            entries = build_lean_library_index(resolved, library_name=library_name)
        except OSError as exc:
            if audit_log is not None:
                audit_log.append(f"Warning: failed to index library directory {root}: {exc}")
            return None
        return LocalLibraryIndex(entries)

    return None


def _search_local_library(
    query: str,
    library_name: str,
    root: Path,
    audit_log: list[str] | None = None,
    allowed_kinds: frozenset[str] | None = None,
) -> list[LibraryHit]:
    """Search either a `.json`/`.json.gz` declaration index or a directory of `.lean` files."""
    if not _tokenize(query):
        return []
    index = _load_or_build_local_index(root, library_name, audit_log=audit_log)
    if index is None:
        return []
    return index.search(
        query,
        library_name=library_name,
        default_source_ref=str(root),
        allowed_kinds=allowed_kinds,
        limit=5,
    )


def _search_lean_explore_cli(
    query: str,
    packages: list[str],
    audit_log: list[str] | None = None,
) -> list[LibraryHit]:
    """Invoke `lean-explore` CLI if installed locally on explicit PATH (never Windows CWD)."""
    import tempfile
    from .verifier import _resolve_binary_on_explicit_path, _run_subprocess

    exe_path = _resolve_binary_on_explicit_path("lean-explore", forbidden_root=Path.cwd())
    if exe_path is None:
        return []
    clean_q = _CITE_PREFIX_RE.sub("", query).strip().lstrip("-").strip()
    if not clean_q:
        return []
    cmd = [str(exe_path), "search", clean_q, "--json", "--limit", "5"]
    if packages:
        cmd.extend(["--packages", ",".join(packages)])
    rc, stdout_str, stderr_str = _run_subprocess(cmd, Path(tempfile.gettempdir()), timeout=15)
    if rc == 124 or rc == 127:
        if audit_log is not None:
            audit_log.append(f"Warning: lean-explore lookup failed for '{query}': {stderr_str[:200]}")
        return []

    if rc != 0 or not stdout_str.strip():
        if audit_log is not None and rc != 0:
            audit_log.append(
                f"Warning: lean-explore exited rc={rc} for '{query}': "
                f"{stderr_str.strip()[:200]}"
            )
        return []

    try:
        payload = json.loads(stdout_str)
    except json.JSONDecodeError as exc:
        if audit_log is not None:
            audit_log.append(f"Warning: malformed lean-explore JSON for '{query}': {exc}")
        return []

    if isinstance(payload, list):
        items = payload
    elif isinstance(payload, dict) and isinstance(payload.get("results"), list):
        items = payload["results"]
    else:
        if audit_log is not None:
            audit_log.append(f"Warning: unexpected lean-explore JSON shape for '{query}'")
        return []

    q_tokens = _tokenize(query)
    hits: list[LibraryHit] = []
    for item in items:
        if not isinstance(item, dict):
            continue
        decl_name = str(item.get("name", "")).strip()
        if not decl_name:
            continue
        sig = str(item.get("type", item.get("signature", "")))
        raw_score = item.get("score")
        score: float
        if raw_score is not None:
            try:
                score = float(raw_score)
            except (TypeError, ValueError):
                score = _score_overlap(q_tokens, _tokenize(f"{decl_name} {sig}"))
        else:
            score = _score_overlap(q_tokens, _tokenize(f"{decl_name} {sig}"))
        hits.append(
            LibraryHit(
                library=str(item.get("package", "lean-explore")),
                declaration_name=decl_name,
                signature=sig,
                source_ref=str(item.get("module", item.get("url", "lean-explore"))),
                score=score,
                axioms_clean=True,
                module_name=str(item.get("module", "")),
            )
        )
    hits.sort(key=lambda h: h.score, reverse=True)
    return hits


def _match_local_index(lib_name: str, local_indices: dict[str, Path]) -> Path | None:
    key = lib_name.lower()
    if key in local_indices:
        return local_indices[key]
    for k, path in local_indices.items():
        if k.startswith(f"{key}_") or k.startswith(f"{key}-") or k == f"{key}4":
            return path
    return None


def _has_acceptable_hit(hits: list[LibraryHit]) -> bool:
    return any(h.axioms_clean and h.score >= _MIN_ACCEPT_SCORE for h in hits)


def _collect_configured_indices(
    config: PipelineConfig,
    extra_indices: dict[str, Path] | None = None,
) -> tuple[dict[str, Path], list[tuple[str, Path]]]:
    local_indices: dict[str, Path] = {k.lower(): v for k, v in (extra_indices or {}).items()}
    unmatched_local_entries: list[tuple[str, Path]] = [
        (k, v) for k, v in (extra_indices or {}).items() if k.lower() != "mathlib"
    ]
    for idx_path_str in config.local_library_paths:
        if "=" in idx_path_str and not Path(idx_path_str).exists():
            alias, raw_p = idx_path_str.split("=", 1)
            alias_clean = alias.strip()
            p = Path(raw_p.strip())
            local_indices[alias_clean.lower()] = p
            if alias_clean.lower() != "mathlib":
                unmatched_local_entries.append((alias_clean, p))
        else:
            p = Path(idx_path_str)
            stem = _path_stem_clean(p)
            local_indices.setdefault(stem.lower(), p)
            if stem.lower() != "mathlib":
                unmatched_local_entries.append((stem, p))
    return local_indices, unmatched_local_entries


def resolve_prerequisites(
    dag: PaperDAG,
    config: PipelineConfig,
    extra_indices: dict[str, Path] | None = None,
) -> list[str]:
    """Search primary + strictly at most 2 secondary Lean libraries; else formalize from scratch."""
    actions: list[str] = []
    secondary_libs = config.secondary_libraries[:_MAX_SECONDARY_LIBRARIES]
    local_indices, unmatched_local_entries = _collect_configured_indices(config, extra_indices)

    used_lean_names = {n.lean_name for n in dag.nodes.values() if n.lean_name}
    resolved_cache: dict[str, LibraryHit | None] = {}

    pending_prereqs: list[tuple[str, str]] = []
    for nid in list(dag.topological_order):
        node = dag.nodes[nid]
        for cited_key in node.cited_prerequisites:
            pending_prereqs.append((nid, cited_key))

    for parent_id, cited_key in pending_prereqs:
        prereq_id = f"prereq:{cited_key}"
        if prereq_id in dag.nodes:
            if prereq_id not in dag.nodes[parent_id].dependencies:
                dag.nodes[parent_id].dependencies.append(prereq_id)
            continue

        if cited_key in resolved_cache and resolved_cache[cited_key] is not None:
            best = resolved_cache[cited_key]
            assert best is not None
            dag.nodes[parent_id].library_hits.append(best)
            dag.nodes[parent_id].imported_from.append(best)
            msg = (
                f"Resolved prerequisite '{cited_key}' for {parent_id} (cached) from "
                f"{best.library}:{best.declaration_name} (score={best.score})"
            )
            actions.append(msg)
            dag.audit_log.append(msg)
            continue

        hits: list[LibraryHit] = []
        # 1. Primary search (Mathlib / Core)
        mathlib_idx = _match_local_index("mathlib", local_indices)
        if mathlib_idx is not None:
            hits.extend(_search_local_library(cited_key, "mathlib", mathlib_idx, dag.audit_log))
        if not _has_acceptable_hit(hits) and config.enable_lean_explore:
            hits.extend(
                _search_lean_explore_cli(cited_key, ["Mathlib", "Batteries", "Std"], dag.audit_log)
            )

        # 2. Secondary search (strictly capped at 2 secondary libraries total across local + remote)
        if not _has_acceptable_hit(hits):
            searched_paths: set[Path] = (
                {mathlib_idx.resolve()} if mathlib_idx is not None else set()
            )
            secondary_count = 0
            remote_candidates: list[str] = []
            for lib in secondary_libs:
                if secondary_count >= _MAX_SECONDARY_LIBRARIES:
                    break
                lib_path = _match_local_index(lib, local_indices)
                if lib_path is not None and lib_path.resolve() not in searched_paths:
                    searched_paths.add(lib_path.resolve())
                    secondary_count += 1
                    hits.extend(_search_local_library(cited_key, lib, lib_path, dag.audit_log))
                else:
                    remote_candidates.append(lib)

            remaining_slots = max(0, _MAX_SECONDARY_LIBRARIES - secondary_count)
            unsearched_locals: list[tuple[str, Path]] = []
            seen_unsearched: set[Path] = set()
            for alias, p in unmatched_local_entries:
                rp = p.resolve()
                if rp not in searched_paths and rp not in seen_unsearched:
                    seen_unsearched.add(rp)
                    unsearched_locals.append((alias, p))
            for alias, p in unsearched_locals[:remaining_slots]:
                searched_paths.add(p.resolve())
                secondary_count += 1
                hits.extend(_search_local_library(cited_key, alias, p, dag.audit_log))

            remaining_remote = max(0, _MAX_SECONDARY_LIBRARIES - secondary_count)
            if (
                not _has_acceptable_hit(hits)
                and config.enable_lean_explore
                and remaining_remote > 0
                and remote_candidates
            ):
                hits.extend(
                    _search_lean_explore_cli(
                        cited_key, remote_candidates[:remaining_remote], dag.audit_log
                    )
                )

        clean_hits = sorted(
            [h for h in hits if h.axioms_clean and h.score >= _MIN_ACCEPT_SCORE],
            key=lambda h: h.score,
            reverse=True,
        )
        if clean_hits:
            best = clean_hits[0]
            resolved_cache[cited_key] = best
            dag.nodes[parent_id].library_hits.append(best)
            dag.nodes[parent_id].imported_from.append(best)
            msg = (
                f"Resolved prerequisite '{cited_key}' for {parent_id} from "
                f"{best.library}:{best.declaration_name} (score={best.score})"
            )
            actions.append(msg)
            dag.audit_log.append(msg)
        else:
            # 3. Absent from Mathlib & secondary libraries -> formalize from scratch!
            resolved_cache[cited_key] = None
            prereq_node = PaperNode(
                id=prereq_id,
                kind=NodeKind.PREREQUISITE,
                title=f"Background Prerequisite ({cited_key})",
                latex_body=(
                    f"Absent from Mathlib4 and secondary libraries {secondary_libs}. "
                    f"Formalize prerequisite '{cited_key}' required by '{parent_id}' from scratch."
                ),
                dependencies=[],
                lean_name=_sanitize_lean_name(prereq_id, used=used_lean_names),
                library_hits=hits,
                status=NodeStatus.PENDING,
            )
            dag.nodes[prereq_id] = prereq_node
            dag.nodes[parent_id].dependencies.append(prereq_id)
            msg = (
                f"Prerequisite '{cited_key}' not found cleanly in Mathlib or {secondary_libs}; "
                f"scheduled '{prereq_id}' to formalize from scratch (0 megatheorem axioms)."
            )
            actions.append(msg)
            dag.audit_log.append(msg)

    dag.prerequisites_resolved = True
    dag.topological_order = topological_sort(dag.nodes)
    return actions


def ground_definitions(
    dag: PaperDAG,
    config: PipelineConfig,
    extra_indices: dict[str, Path] | None = None,
) -> list[str]:
    """Stage 2.5: Search primary + up to 2 secondary libraries for canonical definitions/types
    matching `DEFINITION` nodes so Stage 3 reuses existing library APIs instead of reinventing them."""
    def_nodes = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].kind == NodeKind.DEFINITION
    ]
    if not def_nodes:
        return []

    secondary_libs = config.secondary_libraries[:_MAX_SECONDARY_LIBRARIES]
    local_indices, unmatched_local_entries = _collect_configured_indices(config, extra_indices)

    actions: list[str] = []
    mathlib_idx = _match_local_index("mathlib", local_indices)

    for node in def_nodes:
        query = f"{node.title} {node.id}".strip()
        if not _tokenize(query):
            continue
        hits: list[LibraryHit] = []
        if mathlib_idx is not None:
            hits.extend(
                _search_local_library(
                    query,
                    "mathlib",
                    mathlib_idx,
                    dag.audit_log,
                    allowed_kinds=_DEF_DECL_KEYWORDS,
                )
            )
        if not any(h.axioms_clean and h.score >= _MIN_DEF_GROUNDING_SCORE for h in hits):
            if config.enable_lean_explore:
                hits.extend(
                    _search_lean_explore_cli(query, ["Mathlib", "Batteries", "Std"], dag.audit_log)
                )
        if not any(h.axioms_clean and h.score >= _MIN_DEF_GROUNDING_SCORE for h in hits):
            searched_paths: set[Path] = (
                {mathlib_idx.resolve()} if mathlib_idx is not None else set()
            )
            sec_count = 0
            for lib in secondary_libs:
                if sec_count >= _MAX_SECONDARY_LIBRARIES:
                    break
                lib_path = _match_local_index(lib, local_indices)
                if lib_path is not None and lib_path.resolve() not in searched_paths:
                    searched_paths.add(lib_path.resolve())
                    sec_count += 1
                    hits.extend(
                        _search_local_library(
                            query,
                            lib,
                            lib_path,
                            dag.audit_log,
                            allowed_kinds=_DEF_DECL_KEYWORDS,
                        )
                    )
            for alias, p in unmatched_local_entries:
                if sec_count >= _MAX_SECONDARY_LIBRARIES:
                    break
                rp = p.resolve()
                if rp not in searched_paths:
                    searched_paths.add(rp)
                    sec_count += 1
                    hits.extend(
                        _search_local_library(
                            query,
                            alias,
                            p,
                            dag.audit_log,
                            allowed_kinds=_DEF_DECL_KEYWORDS,
                        )
                    )

        clean_hits = sorted(
            [h for h in hits if h.axioms_clean and h.score >= _MIN_DEF_GROUNDING_SCORE],
            key=lambda h: h.score,
            reverse=True,
        )[:3]
        if clean_hits:
            node.concept_groundings = clean_hits
            best = clean_hits[0]
            msg = (
                f"Stage 2.5 grounded definition `{node.id}` to existing API "
                f"{best.library}:{best.declaration_name} (score={best.score})"
            )
            actions.append(msg)
            dag.audit_log.append(msg)
    return actions
