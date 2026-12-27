"""Stage 2: Cross-library prerequisite search with fallback to formalizing from scratch.

Search order for any cited background theorem absent from Mathlib4:
  1. Primary library (Mathlib4 / Core Lean via local index or LeanExplore)
  2. Strictly at most 2 secondary Lean 4 libraries (e.g., ATLAS, PaperLib, local paths, LeanExplore)
  3. If no clean high-confidence hit is found -> inject an upstream `PREREQUISITE` node into the
     DAG to formalize from scratch (zero unproved @[megatheorem] axioms).
"""

from __future__ import annotations

import json
from pathlib import Path
import re

from .config import PipelineConfig
from .ingest import _sanitize_lean_name, topological_sort
from .lean_syntax import is_valid_lean_ident, strip_lean_comments
from .models import LibraryHit, NodeKind, NodeStatus, PaperDAG, PaperNode

_LEAN_DECL_RE = re.compile(
    r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(?P<kw>theorem|lemma|def|structure|abbrev|class|inductive|axiom)\s+(?P<name>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?P<sig>[^\n]*)"
)
_DEF_DECL_KEYWORDS: frozenset[str] = frozenset({"def", "structure", "abbrev", "class", "inductive"})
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


def _score_overlap(q_tokens: set[str], d_tokens: set[str]) -> float:
    if not q_tokens or not d_tokens:
        return 0.0
    common = len(q_tokens & d_tokens)
    recall = common / len(q_tokens)
    precision = common / len(d_tokens)
    if len(q_tokens) == 1:
        return round(min(1.0, 0.50 * recall + 0.50 * precision), 3)
    return round(min(1.0, 0.85 * recall + 0.15 * precision), 3)


def _search_local_library(
    query: str,
    library_name: str,
    root: Path,
    audit_log: list[str] | None = None,
    allowed_kinds: frozenset[str] | None = None,
) -> list[LibraryHit]:
    """Search either a JSON declaration index or a directory of `.lean` files (skipping `.lake`/`.git`)."""
    q_tokens = _tokenize(query)
    if not q_tokens:
        return []
    if not root.exists():
        if audit_log is not None:
            audit_log.append(f"Warning: configured library path `{root}` ({library_name}) does not exist.")
        return []

    hits: list[LibraryHit] = []
    if root.is_file() and root.suffix == ".json":
        try:
            entries = json.loads(root.read_text(encoding="utf-8"))
            if not isinstance(entries, list):
                raise ValueError("JSON library index must be a list of declaration objects")
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            if audit_log is not None:
                audit_log.append(f"Warning: failed to load library index {root}: {exc}")
            return []

        for entry in entries:
            if not isinstance(entry, dict) or not entry.get("name"):
                continue
            if allowed_kinds is not None:
                ek = str(entry.get("kind", "")).strip().lower()
                if ek and ek not in allowed_kinds:
                    continue
            blob = f"{entry.get('name', '')} {entry.get('signature', '')} {entry.get('doc', '')}"
            score = _score_overlap(q_tokens, _tokenize(blob))
            if score >= 0.45:
                hits.append(
                    LibraryHit(
                        library=library_name,
                        declaration_name=str(entry["name"]),
                        signature=str(entry.get("signature", "")),
                        source_ref=str(entry.get("source_ref", str(root))),
                        score=score,
                        axioms_clean=bool(entry.get("axioms_clean", True)),
                        library_root=str(entry.get("library_root", "")),
                        module_name=str(entry.get("module_name", "")),
                    )
                )
    elif root.is_dir():
        resolved_root = str(root.resolve())
        for lean_file in sorted(root.rglob("*.lean")):
            rel_parts = lean_file.relative_to(root).parts
            if ".lake" in rel_parts or ".git" in rel_parts:
                continue
            if len(rel_parts) == 1 and lean_file.name.lower() == "lakefile.lean":
                continue
            mod_parts = lean_file.relative_to(root).with_suffix("").parts
            mod_name = ".".join(mod_parts) if all(is_valid_lean_ident(p) for p in mod_parts) else ""
            try:
                raw = lean_file.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            cleaned = strip_lean_comments(raw)
            matches = list(_LEAN_DECL_RE.finditer(cleaned))
            for idx, m in enumerate(matches):
                kw = m.group("kw")
                if kw == "axiom":
                    continue
                if allowed_kinds is not None and kw not in allowed_kinds:
                    continue
                name = m.group("name")
                sig = m.group("sig").strip()
                block_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
                decl_block = cleaned[m.start() : block_end]
                score = _score_overlap(q_tokens, _tokenize(f"{name} {sig}"))
                if score >= 0.45:
                    hits.append(
                        LibraryHit(
                            library=library_name,
                            declaration_name=name,
                            signature=sig,
                            source_ref=str(lean_file),
                            score=score,
                            axioms_clean=not bool(_DIRTY_DECL_RE.search(decl_block)),
                            library_root=resolved_root,
                            module_name=mod_name,
                        )
                    )
    hits.sort(key=lambda h: (h.axioms_clean, h.score), reverse=True)
    return hits[:5]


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


def resolve_prerequisites(
    dag: PaperDAG,
    config: PipelineConfig,
    extra_indices: dict[str, Path] | None = None,
) -> list[str]:
    """Search primary + strictly at most 2 secondary Lean libraries; else formalize from scratch."""
    actions: list[str] = []
    secondary_libs = config.secondary_libraries[:_MAX_SECONDARY_LIBRARIES]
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
            local_indices.setdefault(p.stem.lower(), p)
            if p.stem.lower() != "mathlib":
                unmatched_local_entries.append((p.stem, p))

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
            local_indices.setdefault(p.stem.lower(), p)
            if p.stem.lower() != "mathlib":
                unmatched_local_entries.append((p.stem, p))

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
