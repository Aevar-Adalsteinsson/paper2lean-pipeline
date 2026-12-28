"""Stage 1: Paper ingestion (.tex) and Dependency DAG extraction."""

from __future__ import annotations

from collections import deque
from pathlib import Path
import re

from .lean_syntax import LEAN_RESERVED_KEYWORDS
from .models import NodeKind, PaperDAG, PaperNode

ENV_TO_KIND: dict[str, NodeKind] = {
    "assumption": NodeKind.ASSUMPTION,
    "assumptions": NodeKind.ASSUMPTION,
    "definition": NodeKind.DEFINITION,
    "defn": NodeKind.DEFINITION,
    "dfn": NodeKind.DEFINITION,
    "lemma": NodeKind.LEMMA,
    "lem": NodeKind.LEMMA,
    "observation": NodeKind.LEMMA,
    "obs": NodeKind.LEMMA,
    "claim": NodeKind.LEMMA,
    "fact": NodeKind.LEMMA,
    "proposition": NodeKind.PROPOSITION,
    "prop": NodeKind.PROPOSITION,
    "theorem": NodeKind.THEOREM,
    "thm": NodeKind.THEOREM,
    "conjecture": NodeKind.THEOREM,
    "conj": NodeKind.THEOREM,
    "corollary": NodeKind.COROLLARY,
    "cor": NodeKind.COROLLARY,
}

_CONJECTURE_ENV_NAMES: frozenset[str] = frozenset({"conjecture", "conj"})

_DISPLAY_TO_KIND: dict[str, NodeKind] = {
    "assumption": NodeKind.ASSUMPTION,
    "assumptions": NodeKind.ASSUMPTION,
    "definition": NodeKind.DEFINITION,
    "lemma": NodeKind.LEMMA,
    "observation": NodeKind.LEMMA,
    "claim": NodeKind.LEMMA,
    "fact": NodeKind.LEMMA,
    "proposition": NodeKind.PROPOSITION,
    "theorem": NodeKind.THEOREM,
    "conjecture": NodeKind.THEOREM,
    "corollary": NodeKind.COROLLARY,
}

_NEWTHEOREM_RE = re.compile(
    r"\\newtheorem\*?\s*\{(?P<env>[A-Za-z][A-Za-z0-9*_-]*)\}\s*(?:\[[^\]]*\]\s*)?\{(?P<disp>[^}]+)\}",
    re.IGNORECASE,
)
_ENV_NAMES = "|".join(re.escape(k) for k in ENV_TO_KIND.keys())
_BEGIN_ENV_RE = re.compile(rf"\\begin\{{(?P<env>{_ENV_NAMES})\}}", re.IGNORECASE)
_BEGIN_PROOF_RE = re.compile(r"^\s*(?:\\noindent\s*)?\\begin\{proof\}", re.IGNORECASE)
_PROOF_TOKEN_RE = re.compile(r"\\(begin|end)\{proof\}", re.IGNORECASE)
_LABEL_RE = re.compile(r"\\label\{([^}]+)\}")
_USES_RE = re.compile(r"\\uses\{([^}]+)\}")
_REF_RE = re.compile(r"\\(?P<cmd>(?:eq|c|C|auto)?ref)\{(?P<arg>[^}]+)\}")
_CITE_RE = re.compile(r"\\cite(?:p|t|alp|alt)?(?:\[[^\]]*\]){0,2}\{([^}]+)\}")
_COMMENT_ENV_RE = re.compile(r"\\begin\{comment\}.*?\\end\{comment\}", re.DOTALL | re.IGNORECASE)


def _strip_latex_comments(text: str) -> str:
    """Remove unescaped `% ...` LaTeX comments and `\\begin{comment}...\\end{comment}` blocks."""
    out_lines: list[str] = []
    for line in text.splitlines():
        i = 0
        cut = len(line)
        while i < len(line):
            if line[i] == "%":
                # Count consecutive backslashes immediately before `%`
                bs = 0
                j = i - 1
                while j >= 0 and line[j] == "\\":
                    bs += 1
                    j -= 1
                if bs % 2 == 0:
                    cut = i
                    break
            i += 1
        out_lines.append(line[:cut])
    stripped = "\n".join(out_lines)
    return _COMMENT_ENV_RE.sub("", stripped)


def _read_balanced(text: str, start: int, open_ch: str, close_ch: str) -> tuple[str, int] | None:
    """Read a balanced `{...}` or `[...]` group starting at `start`, returning (inner, end_idx)."""
    if start >= len(text) or text[start] != open_ch:
        return None
    depth = 0
    i = start
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[start + 1 : i], i + 1
        i += 1
    return None


def _skip_ws(text: str, pos: int) -> int:
    while pos < len(text) and text[pos].isspace():
        pos += 1
    return pos


def _find_matching_proof_end(tail: str, start: int) -> tuple[int, int] | None:
    """Find matching `\\end{proof}` respecting nested `\\begin{proof}...\\end{proof}` blocks."""
    depth = 1
    for m in _PROOF_TOKEN_RE.finditer(tail, start):
        if m.group(1).lower() == "begin":
            depth += 1
        else:
            depth -= 1
            if depth == 0:
                return m.start(), m.end()
    return None


_SECTION_RE = re.compile(
    r"\\(?P<sec>(?:sub|subsub)?section|paragraph)\*?\s*", re.IGNORECASE
)
_SECTION_LEVELS: dict[str, int] = {
    "section": 1,
    "subsection": 2,
    "subsubsection": 3,
    "paragraph": 4,
}
_SECTION_PROOF_TARGET_RE = re.compile(
    r"(?:proof\s+of\s+(?:(?:the\s+)?(?:lower|upper)\s+bound\s+in\s+)?"
    r"(?:(?:theorems?|propositions?|lemmas?|corollaries?|corollary)\s*[~\s]*)?\(?\s*"
    r"|devoted\s+to\s+(?:the\s+)?proof\s+of\s+(?:(?:theorems?|propositions?|lemmas?|corollaries?|corollary)\s*[~\s]*)?\(?\s*"
    r"|(?:in\s+)?this\s+section[,\s]+(?:we\s+)?(?:first\s+)?(?:prove|establish)\s+(?:(?:theorems?|propositions?|lemmas?|corollaries?|corollary)\s*[~\s]*)?\(?\s*)"
    r"\\(?:eq|c|C|auto)?ref\{([^}]+)\}",
    re.IGNORECASE,
)


def _build_env_map_from_preamble(preamble: str) -> tuple[dict[str, NodeKind], set[str]]:
    """Extend default `ENV_TO_KIND` with custom `\\newtheorem{env}{Display}` aliases from preamble."""
    env_map = dict(ENV_TO_KIND)
    conj_envs = set(_CONJECTURE_ENV_NAMES)
    for m in _NEWTHEOREM_RE.finditer(preamble):
        env_name = m.group("env").strip().lower()
        disp = re.sub(r"[^a-z]+", " ", m.group("disp").lower()).strip()
        matched_word = next((w for w in disp.split() if w in _DISPLAY_TO_KIND), "")
        if env_name and env_name not in env_map and matched_word:
            env_map[env_name] = _DISPLAY_TO_KIND[matched_word]
            if matched_word == "conjecture":
                conj_envs.add(env_name)
    return env_map, conj_envs


def _parse_ref_targets(
    cmd: str,
    raw_arg: str,
    known_labels: set[str] | None = None,
) -> list[str]:
    """Extract reference target(s) without splitting comma-containing single labels in `\\ref`/`\\eqref`."""
    cleaned = raw_arg.strip()
    if not cleaned:
        return []
    if known_labels is not None and cleaned in known_labels:
        return [cleaned]
    if cmd.lower() in {"cref", "uses"}:
        return [item.strip() for item in cleaned.split(",") if item.strip()]
    return [cleaned]


def _extract_refs(
    text_blob: str,
    known_labels: set[str] | None = None,
) -> list[str]:
    out: list[str] = []
    for rm in _REF_RE.finditer(text_blob):
        for item in _parse_ref_targets(rm.group("cmd"), rm.group("arg"), known_labels):
            if item not in out:
                out.append(item)
    return out


def _clean_latex_title(raw: str) -> str:
    """Normalize LaTeX linebreaks (`\\\\`, `\\\\[2pt]`, `\\\\*`) and whitespace in titles."""
    cleaned = re.sub(r"\\\\\*?(?:\[[^\]]*\])?", " ", raw)
    return re.sub(r"\s+", " ", cleaned).strip()


def _extract_title(text: str, fallback: str) -> str:
    m = re.search(r"\\title\b", text)
    if not m:
        return fallback
    pos = _skip_ws(text, m.end())
    if pos < len(text) and text[pos] == "[":
        opt = _read_balanced(text, pos, "[", "]")
        if opt:
            pos = _skip_ws(text, opt[1])
    grp = _read_balanced(text, pos, "{", "}")
    return _clean_latex_title(grp[0]) if grp else fallback


def _can_reach(nodes: dict[str, PaperNode], start: str, target: str) -> bool:
    """Return True if `target` is reachable from `start` via `dependencies` (for cycle avoidance)."""
    seen: set[str] = set()
    stack = [start]
    while stack:
        cur = stack.pop()
        if cur == target:
            return True
        if cur in seen or cur not in nodes:
            continue
        seen.add(cur)
        stack.extend(nodes[cur].dependencies)
    return False


def _sanitize_lean_name(raw_id: str, used: set[str] | None = None) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]+", "_", raw_id).strip("_")
    if not cleaned:
        cleaned = "item"
    if cleaned[0].isdigit() or cleaned in LEAN_RESERVED_KEYWORDS:
        cleaned = f"n_{cleaned}"
    if used is not None:
        base = cleaned
        suffix = 2
        while cleaned in used:
            cleaned = f"{base}_{suffix}"
            suffix += 1
        used.add(cleaned)
    return cleaned


def _find_cycle_witness(nodes: dict[str, PaperNode], remaining: list[str]) -> list[str]:
    """Find a concrete directed cycle path among `remaining` nodes for actionable diagnostics."""
    rem_set = set(remaining)
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []

    def dfs(u: str) -> list[str] | None:
        state[u] = 1
        stack.append(u)
        for v in nodes[u].dependencies:
            if v not in rem_set or v == u:
                continue
            st = state.get(v, 0)
            if st == 1:
                idx = stack.index(v)
                return stack[idx:] + [v]
            if st == 0:
                found = dfs(v)
                if found:
                    return found
        stack.pop()
        state[u] = 2
        return None

    for nid in remaining:
        if state.get(nid, 0) == 0:
            cyc = dfs(nid)
            if cyc:
                return cyc
    return remaining


def topological_sort(nodes: dict[str, PaperNode]) -> list[str]:
    """Kahn's algorithm over PaperDAG; raises ValueError with concrete cycle path on cycles."""
    in_degree: dict[str, int] = {nid: 0 for nid in nodes}
    dependents: dict[str, list[str]] = {nid: [] for nid in nodes}

    for nid, node in nodes.items():
        for dep in node.dependencies:
            if dep in nodes and dep != nid:
                in_degree[nid] += 1
                dependents[dep].append(nid)

    queue: deque[str] = deque(sorted(nid for nid, deg in in_degree.items() if deg == 0))
    order: list[str] = []

    while queue:
        curr = queue.popleft()
        order.append(curr)
        for nxt in sorted(dependents[curr]):
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                queue.append(nxt)

    if len(order) != len(nodes):
        remaining = sorted(set(nodes) - set(order))
        cycle_path = _find_cycle_witness(nodes, remaining)
        raise ValueError(
            f"Dependency cycle detected among nodes: {remaining} (cycle: {' -> '.join(cycle_path)})"
        )
    return order


_ENV_WRAPPER_NEWCMD_RE = re.compile(
    r"\\(?:(?:re)?newcommand|providecommand)\*?\s*\{?\\(?P<macro>[A-Za-z]+)\}?\s*"
    r"\{\s*(?P<target>\\(?:begin|end)\{(?P<env>[A-Za-z][A-Za-z0-9*_-]*)\})\s*\}",
    re.IGNORECASE,
)
_ENV_WRAPPER_DEF_RE = re.compile(
    r"\\def\s*\\(?P<macro>[A-Za-z]+)\s*"
    r"\{\s*(?P<target>\\(?:begin|end)\{(?P<env>[A-Za-z][A-Za-z0-9*_-]*)\})\s*\}",
    re.IGNORECASE,
)
_EXPANDABLE_AUX_ENVS: frozenset[str] = frozenset(
    {
        "proof",
        "equation",
        "equation*",
        "align",
        "align*",
        "gather",
        "gather*",
        "eqnarray",
        "eqnarray*",
        "multline",
        "multline*",
    }
)


def _read_tex_source(tex_path: Path) -> tuple[str, str | None]:
    """Read a LaTeX file as UTF-8 (with BOM support), falling back cleanly on legacy arXiv encodings."""
    raw_bytes = tex_path.read_bytes()
    for enc in ("utf-8-sig", "cp1252", "latin-1"):
        try:
            text = raw_bytes.decode(enc)
            note = None if enc == "utf-8-sig" else (
                f"Warning: `{tex_path.name}` is not valid UTF-8; decoded using `{enc}` fallback."
            )
            return text, note
        except UnicodeDecodeError:
            continue
    return raw_bytes.decode("latin-1", errors="replace"), (
        f"Warning: `{tex_path.name}` decoded using `latin-1` fallback."
    )


def _expand_env_wrapper_macros(preamble: str, body: str, env_map: dict[str, NodeKind]) -> str:
    """Expand zero-argument preamble macros like `\\newcommand{\\bt}{\\begin{theorem}}` in `body`."""
    allowed_envs = set(env_map.keys()) | _EXPANDABLE_AUX_ENVS
    macros: dict[str, str] = {}
    for pattern in (_ENV_WRAPPER_NEWCMD_RE, _ENV_WRAPPER_DEF_RE):
        for m in pattern.finditer(preamble):
            macro = m.group("macro")
            env_name = m.group("env").strip().lower()
            if env_name in allowed_envs:
                macros[macro] = m.group("target")
    if not macros:
        return body
    pat = re.compile(
        r"(?P<bs>\\+)(?P<name>"
        + "|".join(re.escape(k) for k in sorted(macros.keys(), key=len, reverse=True))
        + r")(?![A-Za-z])"
    )

    def _repl(m: re.Match[str]) -> str:
        bs = m.group("bs")
        if len(bs) % 2 == 0:
            # Preceded by `\\` (LaTeX linebreak), NOT an invocation of `\macro`!
            return m.group(0)
        return bs[:-1] + macros[m.group("name")]

    return pat.sub(_repl, body)


_REF_WRAPPER_HEAD_RE = re.compile(
    r"(?:\\(?:(?:re)?newcommand|providecommand)\*?\s*\{?\\(?P<macro1>[A-Za-z]+)\}?\s*\[1\]\s*"
    r"|\\def\s*\\(?P<macro2>[A-Za-z]+)\s*#1\s*)",
    re.IGNORECASE,
)
_INNER_REF_ARG1_RE = re.compile(r"\\(?:eq|c|C|auto)?ref\{#1\}", re.IGNORECASE)


def _expand_ref_wrapper_macros(preamble: str, body: str) -> str:
    """Expand 1-arg preamble ref macros (supporting nested braces like `\\textbf{Theorem~\\ref{#1}}`)."""
    macros: dict[str, str] = {}
    for m in _REF_WRAPPER_HEAD_RE.finditer(preamble):
        macro = m.group("macro1") or m.group("macro2") or ""
        if not macro or macro.lower() in {"ref", "eqref", "cref", "autoref", "label", "uses"}:
            continue
        pos = _skip_ws(preamble, m.end())
        if pos < len(preamble) and preamble[pos] == "{":
            grp = _read_balanced(preamble, pos, "{", "}")
            if grp and _INNER_REF_ARG1_RE.search(grp[0]):
                macros[macro] = grp[0]
    if not macros:
        return body
    pat = re.compile(
        r"(?P<bs>\\+)(?P<name>"
        + "|".join(re.escape(k) for k in sorted(macros.keys(), key=len, reverse=True))
        + r")(?![A-Za-z])\s*\{(?P<arg>[^}]+)\}"
    )

    def _repl(m: re.Match[str]) -> str:
        bs = m.group("bs")
        if len(bs) % 2 == 0:
            return m.group(0)
        return bs[:-1] + macros[m.group("name")].replace("#1", m.group("arg"))

    return pat.sub(_repl, body)


def ingest_latex(tex_path: Path, strict_labels: bool = False) -> PaperDAG:
    """Parse a LaTeX paper into a typed, topologically sorted PaperDAG."""
    raw_text, decode_note = _read_tex_source(tex_path)
    text = _strip_latex_comments(raw_text)
    title = _extract_title(text, tex_path.stem)

    # Scan strictly between `\begin{document}` and `\end{document}` when present
    doc_match = re.search(r"\\begin\{document\}", text, re.IGNORECASE)
    end_doc_match = re.search(r"\\end\{document\}", text, re.IGNORECASE)
    preamble = text[: doc_match.start()] if doc_match else ""
    env_map, conj_envs = _build_env_map_from_preamble(preamble)
    env_names_pat = "|".join(re.escape(k) for k in sorted(env_map.keys(), key=len, reverse=True))
    begin_env_re = re.compile(rf"\\begin\{{(?P<env>{env_names_pat})\}}", re.IGNORECASE)

    if end_doc_match and (not doc_match or end_doc_match.start() > doc_match.end()):
        text = text[: end_doc_match.start()]
    pos = doc_match.end() if doc_match else 0
    if preamble:
        expanded_tail = _expand_env_wrapper_macros(preamble, text[pos:], env_map)
        expanded_tail = _expand_ref_wrapper_macros(preamble, expanded_tail)
        text = text[:pos] + expanded_tail
    doc_start = pos

    nodes: dict[str, PaperNode] = {}
    standing_assumptions: list[str] = []
    audit_log: list[str] = []
    if decode_note:
        audit_log.append(decode_note)
    used_lean_names: set[str] = set()
    explicit_uses: dict[str, list[str]] = {}
    body_refs: dict[str, list[str]] = {}
    proof_refs: dict[str, list[str]] = {}
    header_cites: dict[str, list[str]] = {}
    node_spans: dict[str, tuple[int, int]] = {}
    proof_label_to_node: dict[str, str] = {}
    body_label_to_node: dict[str, str] = {}
    consumed_proof_spans: list[tuple[int, int]] = []
    auto_counter = 0

    while True:
        match = begin_env_re.search(text, pos)
        if not match:
            break
        env_raw = match.group("env")
        kind = env_map[env_raw.lower()]
        cursor = _skip_ws(text, match.end())

        opt_title = ""
        if cursor < len(text) and text[cursor] == "[":
            opt_res = _read_balanced(text, cursor, "[", "]")
            if opt_res:
                opt_title = _clean_latex_title(opt_res[0])
                cursor = opt_res[1]

        end_re = re.compile(rf"\\end\{{{re.escape(env_raw)}\}}", re.IGNORECASE)
        end_m = end_re.search(text, cursor)
        if not end_m:
            pos = cursor
            continue

        raw_body = text[cursor : end_m.start()].strip()
        block_end = end_m.end()
        pos = block_end

        body_no_eq = re.sub(
            r"\\begin\{(?:equation|align|gather|eqnarray|multline)\*?\}.*?\\end\{(?:equation|align|gather|eqnarray|multline)\*?\}",
            "",
            raw_body,
            flags=re.DOTALL | re.IGNORECASE,
        )
        label_match = _LABEL_RE.search(body_no_eq) or _LABEL_RE.search(raw_body)
        extracted_label = label_match.group(1).strip() if label_match else ""
        if extracted_label:
            node_id = extracted_label
            if node_id in nodes:
                if strict_labels:
                    raise ValueError(f"Duplicate LaTeX \\label{{{node_id}}} in {tex_path}")
                dup_idx = 2
                while f"{node_id}__dup{dup_idx}" in nodes:
                    dup_idx += 1
                disambig = f"{node_id}__dup{dup_idx}"
                audit_log.append(
                    f"Warning: duplicate LaTeX \\label{{{node_id}}} in `{tex_path.name}` "
                    f"disambiguated as `{disambig}`."
                )
                node_id = disambig
        else:
            auto_counter += 1
            node_id = f"{kind.value}_{auto_counter}"
            while node_id in nodes:
                auto_counter += 1
                node_id = f"{kind.value}_{auto_counter}"

        # Match adjacent proof block — ONLY when its optional header does NOT name a different node!
        tail = text[block_end:]
        latex_proof = ""
        pm = _BEGIN_PROOF_RE.match(tail)
        if pm:
            pcursor = _skip_ws(tail, pm.end())
            p_opt_title = ""
            if pcursor < len(tail) and tail[pcursor] == "[":
                popt = _read_balanced(tail, pcursor, "[", "]")
                if popt:
                    p_opt_title = popt[0].strip()
                    pcursor = popt[1]
            # Check if `[Proof of <OtherNode>]` names a different theorem — if so, leave for Pass 2!
            other_refs = [r for r in _extract_refs(p_opt_title) if r != node_id]
            if not other_refs:
                pend = _find_matching_proof_end(tail, pcursor)
                if pend is not None:
                    latex_proof = tail[pcursor : pend[0]].strip()
                    proof_abs_start = block_end + pm.start()
                    proof_abs_end = block_end + pend[1]
                    consumed_proof_spans.append((proof_abs_start, proof_abs_end))
                    # Do NOT advance `pos` past nested theorem/lemma/corollary envs inside the proof
                    if not begin_env_re.search(latex_proof):
                        pos = proof_abs_end

        node_uses: list[str] = []
        combined = opt_title + "\n" + raw_body + "\n" + latex_proof
        for uses_m in _USES_RE.finditer(combined):
            for item in uses_m.group(1).split(","):
                item = item.strip()
                if item and item != node_id and item not in node_uses:
                    node_uses.append(item)

        b_refs = [r for r in _extract_refs(opt_title + "\n" + raw_body) if r != node_id]
        p_refs = [r for r in _extract_refs(latex_proof) if r != node_id]

        cited: list[str] = []
        body_and_proof = raw_body + "\n" + latex_proof
        for cite_m in _CITE_RE.finditer(body_and_proof):
            for item in cite_m.group(1).split(","):
                item = item.strip()
                if item and item not in cited:
                    cited.append(item)

        opt_cited: list[str] = []
        for cite_m in _CITE_RE.finditer(opt_title):
            for item in cite_m.group(1).split(","):
                item = item.strip()
                if item and item not in opt_cited:
                    opt_cited.append(item)
        header_cites[node_id] = opt_cited
        node_spans[node_id] = (match.start(), block_end)
        proof_label_to_node[node_id] = node_id
        body_label_to_node[node_id] = node_id
        for inner_lm in _LABEL_RE.finditer(raw_body):
            lbl = inner_lm.group(1).strip()
            if lbl and lbl not in body_label_to_node:
                body_label_to_node[lbl] = node_id
        outer_only_adj_proof = latex_proof
        for nm in begin_env_re.finditer(latex_proof):
            outer_only_adj_proof = latex_proof[: nm.start()]
            break
        for inner_lm in _LABEL_RE.finditer(outer_only_adj_proof):
            lbl = inner_lm.group(1).strip()
            if lbl and lbl not in proof_label_to_node:
                proof_label_to_node[lbl] = node_id

        clean_body = _USES_RE.sub("", raw_body)
        if label_match:
            clean_body = clean_body.replace(label_match.group(0), "", 1)
        clean_body = clean_body.strip()
        clean_proof = _USES_RE.sub("", latex_proof).strip()

        if kind == NodeKind.ASSUMPTION:
            standing_assumptions.append(f"[{node_id}] {clean_body}")

        explicit_uses[node_id] = node_uses
        body_refs[node_id] = b_refs
        proof_refs[node_id] = p_refs
        nodes[node_id] = PaperNode(
            id=node_id,
            kind=kind,
            title=opt_title or node_id,
            latex_body=clean_body,
            latex_proof=clean_proof,
            dependencies=list(node_uses),
            cited_prerequisites=cited,
            lean_name=_sanitize_lean_name(node_id, used=used_lean_names),
            is_conjecture=(env_raw.lower() in conj_envs),
        )

    all_known_labels: set[str] = set(nodes.keys()) | set(proof_label_to_node.keys()) | set(body_label_to_node.keys())

    # Second pass: attach deferred/multi-target/multi-part `\begin{proof}` blocks, including:
    #   - `\begin{proof}[Proof of Lemmas \ref{a}, \ref{b} and \ref{c}]`
    #   - `\begin{proof}{Proof of Corollary \ref{...}}` (curly braces)
    #   - `\begin{proof} (of Theorem \ref{...})` (body prefix)
    #   - `\subsection/\subsubsection/\paragraph{Proof of ... \ref{...}}` immediately before `\begin{proof}`
    #   - Bare `\begin{proof}` separated from the preceding node by a short prose sentence or `remark`
    def_proof_re = re.compile(r"\\begin\{proof\}", re.IGNORECASE)
    heading_proof_re = re.compile(
        r"\\(?:sub|subsub)?section\*?\s*\{([^}]*)\}\s*$|\\paragraph\*?\s*\{([^}]*)\}\s*$",
        re.IGNORECASE | re.DOTALL,
    )
    scan_pos = doc_start
    while True:
        dm = def_proof_re.search(text, scan_pos)
        if not dm:
            break
        if any(s <= dm.start() < e for s, e in consumed_proof_spans):
            scan_pos = dm.end()
            continue
        pcursor = _skip_ws(text, dm.end())
        proof_opt = ""
        if pcursor < len(text) and text[pcursor] == "[":
            popt = _read_balanced(text, pcursor, "[", "]")
            if popt:
                proof_opt = popt[0].strip()
                pcursor = popt[1]
        elif pcursor < len(text) and text[pcursor] == "{":
            # Handle rare `\begin{proof}{Proof of ...}` curly-brace header
            popt = _read_balanced(text, pcursor, "{", "}")
            if popt and re.search(r"proof\s+of|\\(?:eq|c|C|auto)?ref\{", popt[0], re.IGNORECASE):
                proof_opt = popt[0].strip()
                pcursor = popt[1]
        pend = _find_matching_proof_end(text, pcursor)
        if pend is None:
            scan_pos = pcursor
            continue
        consumed_proof_spans.append((dm.start(), pend[1]))
        scan_pos = pend[1]
        raw_def_proof = text[pcursor : pend[0]].strip()

        # Look for explicit target refs in: (1) proof header, (2) preceding heading, (3) opening "(of ...)"
        header_sources = [proof_opt]
        if not proof_opt:
            prev_chunk = text[max(doc_start, dm.start() - 250) : dm.start()].rstrip()
            hm = heading_proof_re.search(prev_chunk)
            if hm:
                header_sources.append((hm.group(1) or hm.group(2) or "").strip())
            body_head = raw_def_proof[:120]
            if re.match(r"^\s*\(\s*of\b", body_head, re.IGNORECASE):
                header_sources.append(body_head)

        target_ids: list[str] = []
        for src in header_sources:
            if not src:
                continue
            for item in _extract_refs(src, all_known_labels):
                resolved = proof_label_to_node.get(item, body_label_to_node.get(item, item))
                if resolved in nodes and resolved not in target_ids:
                    target_ids.append(resolved)
            if target_ids:
                break

        # Fallback: bare `\begin{proof}` separated from the immediately preceding node by short prose or a remark
        if not target_ids and (not proof_opt or "sketch" in proof_opt.lower()):
            preceding = [
                (ne, nid) for nid, (_ns, ne) in node_spans.items() if ne <= dm.start()
            ]
            if preceding:
                last_end, cand_nid = max(preceding)
                gap = text[last_end : dm.start()]
                if (
                    not nodes[cand_nid].latex_proof
                    and len(gap) <= 600
                    and not _SECTION_RE.search(gap)
                    and not begin_env_re.search(gap)
                ):
                    target_ids = [cand_nid]

        if not target_ids:
            continue

        # Exclude labels belonging to nested theorem/lemma/corollary envs inside this proof
        outer_only_proof = raw_def_proof
        for nm in begin_env_re.finditer(raw_def_proof):
            outer_only_proof = raw_def_proof[: nm.start()]
            break

        cleaned_def_proof = _USES_RE.sub("", raw_def_proof).strip()
        target_id_set = set(target_ids)
        for tid in target_ids:
            target_node = nodes[tid]
            if target_node.latex_proof:
                if cleaned_def_proof not in target_node.latex_proof:
                    target_node.latex_proof = f"{target_node.latex_proof}\n\n{cleaned_def_proof}"
            else:
                target_node.latex_proof = cleaned_def_proof
            for uses_m in _USES_RE.finditer(raw_def_proof):
                for item in uses_m.group(1).split(","):
                    item = item.strip()
                    if item and item not in target_id_set:
                        explicit_uses.setdefault(tid, []).append(item)
                        if item not in target_node.dependencies:
                            target_node.dependencies.append(item)
            for item in _extract_refs(raw_def_proof, all_known_labels):
                if item not in target_id_set and item not in proof_refs.setdefault(tid, []):
                    proof_refs[tid].append(item)
            for cite_m in _CITE_RE.finditer(raw_def_proof):
                for item in cite_m.group(1).split(","):
                    item = item.strip()
                    if item and item not in target_node.cited_prerequisites:
                        target_node.cited_prerequisites.append(item)
            if len(target_ids) == 1:
                for inner_lm in _LABEL_RE.finditer(outer_only_proof):
                    lbl = inner_lm.group(1).strip()
                    if lbl and lbl not in proof_label_to_node and lbl not in nodes:
                        proof_label_to_node[lbl] = tid
                        all_known_labels.add(lbl)

    # First verify hard `\uses{...}` dependencies alone (cycle in explicit `\uses` must still fail)
    for nid, node in nodes.items():
        missing_uses = [u for u in explicit_uses.get(nid, []) if u not in nodes]
        if missing_uses:
            audit_log.append(
                f"Warning: node `{nid}` has unresolved \\uses targets: {missing_uses}"
            )
        node.dependencies = [d for d in node.dependencies if d in nodes and d != nid]
    topological_sort(nodes)

    def _add_soft_dep(nid: str, dep: str, reason: str = "") -> bool:
        if dep not in nodes or dep == nid or dep in nodes[nid].dependencies:
            return False
        if _can_reach(nodes, dep, nid):
            audit_log.append(
                f"Warning: skipped cycle-forming inferred edge `{dep} -> {nid}`"
                + (f" ({reason})" if reason else "")
                + "."
            )
            return False
        nodes[nid].dependencies.append(dep)
        return True

    # Attach soft dependencies in priority order so real proof deps take precedence over informal
    # statement-body cross-references ("In the setting of Theorem \ref{...}"):
    #   Priority 1: Direct node refs in proofs
    for nid in nodes:
        for raw_ref in proof_refs.get(nid, []):
            for item in _parse_ref_targets("cref", raw_ref, all_known_labels):
                if item in nodes:
                    _add_soft_dep(nid, item, "proof ref")
                elif item in proof_label_to_node:
                    _add_soft_dep(nid, proof_label_to_node[item], f"proof inner label {item}")
                elif item in body_label_to_node:
                    _add_soft_dep(nid, body_label_to_node[item], f"body inner label {item}")

    #   Priority 2: Section / subsection / subsubsection proof linking (hierarchical end spans!)
    sec_starts: list[tuple[int, int, str, int]] = []
    for sm in _SECTION_RE.finditer(text, doc_start):
        s_level = _SECTION_LEVELS.get(sm.group("sec").lower(), 1)
        scur = _skip_ws(text, sm.end())
        if scur < len(text) and text[scur] == "[":
            sopt = _read_balanced(text, scur, "[", "]")
            if sopt:
                scur = _skip_ws(text, sopt[1])
        sgrp = _read_balanced(text, scur, "{", "}")
        if sgrp:
            sec_starts.append((sm.start(), sgrp[1], sgrp[0], s_level))

    for s_idx, (s_start, s_body_start, s_title, s_level) in enumerate(sec_starts):
        s_end = len(text)
        for nxt_start, _nxt_body, _nxt_title, nxt_level in sec_starts[s_idx + 1 :]:
            if nxt_level <= s_level:
                s_end = nxt_start
                break
        intro_window = s_title + "\n" + text[s_body_start : min(s_end, s_body_start + 500)]
        targets: list[tuple[str, bool]] = []
        seen_tids: set[str] = set()
        for tm in _SECTION_PROOF_TARGET_RE.finditer(intro_window):
            raw_ref = tm.group(1).strip()
            for item in _parse_ref_targets("cref", raw_ref, all_known_labels):
                resolved = proof_label_to_node.get(item, body_label_to_node.get(item, item))
                if resolved in nodes and resolved not in seen_tids:
                    seen_tids.add(resolved)
                    targets.append((resolved, item != resolved))
        if not targets:
            continue

        sec_text = text[s_body_start:s_end]
        for tid, via_inner_label in targets:
            target_node = nodes[tid]
            t_start, _ = node_spans.get(tid, (0, 0))
            if s_start <= t_start < s_end:
                continue

            sec_nodes = [
                nid
                for nid, (ns, _) in node_spans.items()
                if s_start <= ns < s_end and nid != tid
            ]
            for raw_ref in _extract_refs(sec_text, all_known_labels):
                resolved = proof_label_to_node.get(raw_ref, body_label_to_node.get(raw_ref, raw_ref))
                if resolved in nodes and resolved != tid:
                    item_start, _ = node_spans.get(resolved, (s_end, s_end))
                    if item_start < s_start and resolved not in sec_nodes:
                        sec_nodes.append(resolved)
            added_deps: list[str] = []
            for dep in sec_nodes:
                if _add_soft_dep(tid, dep, "section-level proof"):
                    added_deps.append(dep)
            if not target_node.latex_proof and not sec_nodes and len(sec_text.strip()) > 20:
                target_node.latex_proof = _USES_RE.sub("", sec_text).strip()[:4000]
            if added_deps:
                audit_log.append(
                    f"Info: linked section-level proof dependencies for `{tid}`: {added_deps}"
                )

    #   Priority 3: Lead-in prose linking for unlinked COROLLARY & unproved PROPOSITION/THEOREM nodes
    #   (skip externally cited unproved statements whose header carries `\cite{...}`, since their
    #    true statement-level references are handled by Priority 4)
    for nid, node in nodes.items():
        if node.dependencies:
            continue
        if node.kind != NodeKind.COROLLARY and not (
            node.kind in {NodeKind.PROPOSITION, NodeKind.THEOREM}
            and not node.latex_proof
            and not header_cites.get(nid)
        ):
            continue
        ns, _ = node_spans.get(nid, (doc_start, doc_start))
        lead_start = max(doc_start, ns - 700)
        lead_text = text[lead_start:ns]
        # Restrict to text after the last section or structural environment boundary
        # (do NOT split on display-math `\end{align}` / `\end{equation}` inside the lead-in sentence!)
        for boundary_re in (
            r"\\(?:sub|subsub)?section\*?\s*(?:\[[^\]]*\])?\s*\{",
            rf"\\end\{{(?:{env_names_pat}|proof|remark|example|figure|table|tikzpicture)\}}",
        ):
            bm = list(re.finditer(boundary_re, lead_text, re.IGNORECASE))
            if bm:
                lead_text = lead_text[bm[-1].end() :]
        for raw_ref in _extract_refs(lead_text, all_known_labels):
            target = proof_label_to_node.get(raw_ref, body_label_to_node.get(raw_ref, raw_ref))
            if (
                target in nodes
                and target != nid
                and node_spans.get(target, (ns, ns))[0] < ns
                and _add_soft_dep(nid, target, "lead-in prose")
            ):
                audit_log.append(
                    f"Info: linked {node.kind.value} `{nid}` to lead-in reference `{target}`."
                )
        if node.kind in {NodeKind.PROPOSITION, NodeKind.THEOREM} and not node.latex_proof:
            for cite_m in _CITE_RE.finditer(lead_text):
                for item in cite_m.group(1).split(","):
                    item = item.strip()
                    if item and item not in node.cited_prerequisites:
                        node.cited_prerequisites.append(item)

    #   Priority 4: Direct node refs in theorem/lemma statements (never overwriting proof direction!)
    for nid in nodes:
        for raw_ref in body_refs.get(nid, []):
            for item in _parse_ref_targets("cref", raw_ref, all_known_labels):
                if item in nodes:
                    _add_soft_dep(nid, item, "statement body ref")
                elif item in body_label_to_node:
                    _add_soft_dep(nid, body_label_to_node[item], f"statement inner label {item}")

    # Attach header `\cite{...}` ONLY for unproved nodes (attribution citations on proved nodes
    # are recorded in audit_log instead of injecting spurious PREREQUISITE nodes).
    for nid, node in nodes.items():
        h_cites = header_cites.get(nid, [])
        if not h_cites:
            continue
        if node.latex_proof:
            non_body = [c for c in h_cites if c not in node.cited_prerequisites]
            if non_body:
                audit_log.append(
                    f"Info: treating header citation(s) {non_body} on `{nid}` as attribution "
                    "(self-contained proof present)."
                )
        else:
            for c in h_cites:
                if c not in node.cited_prerequisites:
                    node.cited_prerequisites.append(c)

    if nodes and not any(n.kind == NodeKind.DEFINITION for n in nodes.values()):
        audit_log.append(
            "Note: 0 explicit \\begin{definition} environments found; mathematical definitions "
            "may be embedded in prose and should be supplied in Specs/Defs.lean."
        )

    order = topological_sort(nodes)
    return PaperDAG(
        title=title,
        source_path=str(tex_path),
        standing_assumptions=standing_assumptions,
        nodes=nodes,
        topological_order=order,
        audit_log=audit_log,
    )
