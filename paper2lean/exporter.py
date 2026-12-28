"""Stage 7: Synchronized Blueprint DAG, Companion LaTeX, & Audit Report Exporter."""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path
import re

from .cleanup import BallooningFinding, BridgeWorkOrder
from .config import PipelineConfig
from .formalizer import is_reparse_or_escape, is_symlink_or_junction, safe_write_text
from .lean_syntax import split_declaration_head, strip_lean_comments
from .models import AuditFinding, NodeKind, NodeStatus, PaperDAG, PaperNode, VerificationReport


def _safe_ensure_dir(target_dir: Path, base_dir: Path | None = None) -> None:
    """Create `target_dir` safely without traversing or creating through symlinks/junctions."""
    if base_dir is not None:
        if is_symlink_or_junction(base_dir):
            raise ValueError(f"Refusing to create directory under symlink/junction: {base_dir}")
        rel = target_dir.relative_to(base_dir)
        cur = base_dir
        for part in rel.parts:
            nxt = cur / part
            if is_reparse_or_escape(nxt, cur):
                raise ValueError(f"Refusing to traverse or write through symlink/junction: {nxt}")
            nxt.mkdir(exist_ok=True)
            cur = nxt
        return
    # When no explicit workspace `base_dir` is provided, avoid rejecting OS-level root symlinks
    # (such as macOS `/var -> /private/var` or `/tmp -> /private/tmp`) in `target_dir.parents`,
    # while still refusing if `target_dir` itself is a symlink/junction.
    if is_symlink_or_junction(target_dir):
        raise ValueError(f"Refusing to write through symlink/junction: {target_dir}")
    target_dir.mkdir(parents=True, exist_ok=True)


def _escape_mermaid_label(text: str) -> str:
    cleaned = re.sub(r"[\r\n]+", " ", text)
    return (
        cleaned.replace("&", "&amp;")
        .replace('"', "'")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace("#", "&#35;")
        .replace("`", "'")
    )


def _escape_md_cell(text: str) -> str:
    cleaned = re.sub(r"[\r\n]+", " ", text)
    return cleaned.replace("|", "\\|").replace("`", "'")


def _mermaid_node_id(lean_name: str, fallback: str) -> str:
    raw = re.sub(r"[^A-Za-z0-9_]", "_", lean_name or fallback).strip("_") or "node"
    return f"n_{raw}"


def export_blueprint_markdown(dag: PaperDAG, output_path: Path) -> Path:
    """Export a synchronized Markdown blueprint with a Mermaid dependency DAG."""
    _safe_ensure_dir(output_path.parent)
    lines = [
        f"# Lean 4 Formalization Blueprint: {_escape_md_cell(dag.title)}",
        "",
        f"- **Source paper:** `{_escape_md_cell(dag.source_path)}`",
        f"- **Total DAG nodes:** {len(dag.nodes)}",
        "",
        "## Dependency Graph",
        "",
        "```mermaid",
        "flowchart TD",
    ]

    mermaid_ids: dict[str, str] = {}
    used_mids: set[str] = set()
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        base = _mermaid_node_id(node.lean_name, nid)
        cand = base
        idx = 2
        while cand in used_mids:
            cand = f"{base}_{idx}"
            idx += 1
        used_mids.add(cand)
        mermaid_ids[nid] = cand

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        safe_id = mermaid_ids[nid]
        label = _escape_mermaid_label(f"{node.id} [{node.kind.value}: {node.status.value}]")
        lines.append(f'    {safe_id}["{label}"]')
        for dep in node.dependencies:
            if dep in mermaid_ids:
                lines.append(f"    {mermaid_ids[dep]} --> {safe_id}")

    lines.extend(["```", "", "## Side-by-Side Formalization Index", ""])
    lines.append("| Node ID | Kind | Lean Declaration | Status | Prover Tier | Proof LOC |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- |")
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.proof_lines_after_min > 0:
            if node.proof_lines_before_min > node.proof_lines_after_min:
                loc_str = f"{node.proof_lines_before_min}→{node.proof_lines_after_min}"
            else:
                loc_str = str(node.proof_lines_after_min)
        else:
            loc_str = "-"
        lines.append(
            f"| `{_escape_md_cell(node.id)}` | {node.kind.value} | "
            f"`{_escape_md_cell(node.lean_name)}` | `{node.status.value}` | "
            f"{_escape_md_cell(node.proved_by_tier or '-')} | {loc_str} |"
        )

    lines.append("")
    safe_write_text(output_path, "\n".join(lines), output_path.parent)
    return output_path


def export_audit_report(
    dag: PaperDAG,
    findings: list[AuditFinding],
    verification: VerificationReport | None,
    output_path: Path,
) -> Path:
    """Emit AUDIT_REPORT.md documenting assumptions, cross-library lookups, escalations, and checks."""
    _safe_ensure_dir(output_path.parent)
    lines = [
        f"# Audit Report: {_escape_md_cell(dag.title)}",
        "",
        "## Standing Assumptions",
        "",
    ]
    if dag.standing_assumptions:
        for a in dag.standing_assumptions:
            lines.append(f"- {_escape_md_cell(a)}")
    else:
        lines.append("- *(None extracted)*")

    lines.extend(["", "## Cross-Library Prerequisite Hits", ""])
    any_hits = False
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        for h in node.library_hits:
            any_hits = True
            lines.append(
                f"- `{_escape_md_cell(nid)}` → `{_escape_md_cell(h.library)}:{_escape_md_cell(h.declaration_name)}` "
                f"(score={h.score}, axioms_clean={h.axioms_clean})"
            )
    if not any_hits:
        lines.append("- *(No external library hits recorded)*")

    lines.extend(["", "## Semantic Faithfulness Gate Findings", ""])
    if findings:
        for f in findings:
            lines.append(
                f"- **[{f.severity.upper()} / `{f.code}`]** `{_escape_md_cell(f.node_id)}`: "
                f"{_escape_md_cell(f.message)}"
                + (f" *Suggestion:* {_escape_md_cell(f.suggestion)}" if f.suggestion else "")
            )
    else:
        lines.append("- Clean: 0 errors, 0 warnings.")

    lines.extend(["", "## Escalated / Unproved Nodes", ""])
    escalated = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].status in {NodeStatus.ESCALATED, NodeStatus.FAILED}
        or bool(dag.nodes[nid].escalation_reason)
    ]
    if escalated:
        for n in escalated:
            reason = n.escalation_reason or f"status={n.status.value}"
            lines.append(
                f"- `{_escape_md_cell(n.id)}` (`{n.status.value}`): {_escape_md_cell(reason)}"
            )
    else:
        lines.append("- *(None)*")

    lines.extend(["", "## Hardened Lean 4 Verification Verdict", ""])
    if verification is None:
        lines.append("- Verification has not been executed yet.")
    else:
        if verification.axioms_used:
            axioms_display = verification.axioms_used
        elif verification.comparator_ok or verification.check_ok:
            axioms_display = ["(none / propositional)"]
        else:
            axioms_display = ["(not checked)"]
        lines.extend(
            [
                f"- **Overall Accepted:** `{verification.accepted}`",
                f"- **Static Anti-Cheat & Manifest Audit:** `{verification.static_audit_ok}`",
                f"- **`lake build`:** `{verification.build_ok}`",
                f"- **`lake comparator` / Native Kernel Comparator:** `{verification.comparator_ok}`",
                f"- **`lake check` / `leanchecker`:** `{verification.check_ok}`",
                f"- **Sandboxed (`bwrap`):** `{verification.sandboxed}`",
                f"- **Axioms Used:** `{axioms_display}`",
            ]
        )
        if verification.kernel_verdicts:
            kv_str = ", ".join(
                f"{_escape_md_cell(k)}={_escape_md_cell(v)}"
                for k, v in sorted(verification.kernel_verdicts.items())
            )
            lines.append(f"- **Kernel Verdicts:** `{kv_str}`")
        for w in verification.warnings:
            lines.append(f"- **Warning:** {_escape_md_cell(w)}")
        for e in verification.errors:
            lines.append(f"- **Error:** {_escape_md_cell(e)}")

    lines.extend(["", "## Known Faults & Work Orders", ""])
    if dag.known_faults:
        for fault in dag.known_faults:
            state_lbl = "REPAIRED" if fault.repaired else "OPEN"
            lines.append(
                f"- **[{fault.severity.value.upper()} / {state_lbl} / `{_escape_md_cell(fault.code)}`]** "
                f"`{_escape_md_cell(fault.node_id)}`: {_escape_md_cell(fault.message)}"
            )
    else:
        lines.append("- *(None)*")

    lines.extend(["", "## Decision Cards & Tribunal Rulings", ""])
    if dag.decision_cards:
        for card in dag.decision_cards:
            chosen = (
                card.options[card.chosen_index]
                if (card.chosen_index is not None and 0 <= card.chosen_index < len(card.options))
                else "(pending)"
            )
            lines.append(
                f"- **`{_escape_md_cell(card.id)}`** (`{_escape_md_cell(card.node_id)}`, "
                f"decided by `{_escape_md_cell(card.decided_by or 'pending')}`): "
                f"{_escape_md_cell(card.question)} → *{_escape_md_cell(chosen)}*"
            )
    else:
        lines.append("- *(None)*")

    lines.extend(["", "## Code Conciseness & Minimization Summary", ""])
    proved_nodes = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].proof_lines_after_min > 0
    ]
    if proved_nodes:
        tot_before = sum(n.proof_lines_before_min for n in proved_nodes)
        tot_after = sum(n.proof_lines_after_min for n in proved_nodes)
        saved = max(0, tot_before - tot_after)
        pct = (100.0 * saved / tot_before) if tot_before > 0 else 0.0
        lines.append(
            f"- **Total proof body lines:** {tot_before} → {tot_after} "
            f"(saved {saved} line(s), {pct:.1f}% reduction across {len(proved_nodes)} proved node(s))."
        )
        for n in proved_nodes:
            if n.minimization_note:
                lines.append(
                    f"- `{_escape_md_cell(n.id)}`: {n.proof_lines_before_min}→{n.proof_lines_after_min} lines "
                    f"({_escape_md_cell(n.minimization_note)})"
                )
    else:
        lines.append("- *(No minimized proof metrics recorded yet)*")

    lines.extend(["", "## Pipeline Execution Log", ""])
    if dag.audit_log:
        for entry in dag.audit_log:
            lines.append(f"- {_escape_md_cell(entry)}")
    else:
        lines.append("- *(No log entries)*")

    lines.append("")
    safe_write_text(output_path, "\n".join(lines), output_path.parent)
    return output_path


_UNICODE_TO_LATEX_MATH: dict[str, str] = {
    "ℝ": r"\mathbb{R}",
    "ℕ": r"\mathbb{N}",
    "ℤ": r"\mathbb{Z}",
    "ℚ": r"\mathbb{Q}",
    "ℂ": r"\mathbb{C}",
    "≤": r"\le",
    "≥": r"\ge",
    "≠": r"\ne",
    "→": r"\to",
    "←": r"\leftarrow",
    "↔": r"\leftrightarrow",
    "↦": r"\mapsto",
    "∀": r"\forall",
    "∃": r"\exists",
    "∧": r"\land",
    "∨": r"\lor",
    "¬": r"\neg",
    "∣": r"\mid",
    "⊓": r"\sqcap",
    "⊔": r"\sqcup",
    "⊥": r"\bot",
    "⊤": r"\top",
    "ᶜ": r"{}^{c}",
    "∑": r"\sum",
    "∏": r"\prod",
    "∈": r"\in",
    "∉": r"\notin",
    "⊆": r"\subseteq",
    "∪": r"\cup",
    "∩": r"\cap",
    "⟨": r"\langle",
    "⟩": r"\rangle",
    "×": r"\times",
    "∘": r"\circ",
    "·": r"\cdot",
    "⋙": r"\ggg",
    "α": r"\alpha",
    "β": r"\beta",
    "γ": r"\gamma",
    "δ": r"\delta",
    "ε": r"\varepsilon",
    "ζ": r"\zeta",
    "η": r"\eta",
    "θ": r"\theta",
    "λ": r"\lambda",
    "μ": r"\mu",
    "ν": r"\nu",
    "π": r"\pi",
    "ρ": r"\rho",
    "σ": r"\sigma",
    "τ": r"\tau",
    "φ": r"\varphi",
    "χ": r"\chi",
    "ψ": r"\psi",
    "ω": r"\omega",
    "₀": r"{}_{0}",
    "₁": r"{}_{1}",
    "₂": r"{}_{2}",
    "₃": r"{}_{3}",
    "₄": r"{}_{4}",
    "₅": r"{}_{5}",
    "₆": r"{}_{6}",
    "₇": r"{}_{7}",
    "₈": r"{}_{8}",
    "₉": r"{}_{9}",
    "²": r"{}^{2}",
    "³": r"{}^{3}",
    "ⁿ": r"{}^{n}",
    "∞": r"\infty",
    "∅": r"\emptyset",
    "≈": r"\approx",
    "≡": r"\equiv",
    "⊂": r"\subset",
    "⊃": r"\supset",
    "⊕": r"\oplus",
    "⊗": r"\otimes",
    "‖": r"\|",
    "⇒": r"\Rightarrow",
    "⇔": r"\Leftrightarrow",
    "Γ": r"\Gamma",
    "Δ": r"\Delta",
    "Θ": r"\Theta",
    "Λ": r"\Lambda",
    "Ξ": r"\Xi",
    "Π": r"\Pi",
    "Σ": r"\Sigma",
    "Φ": r"\Phi",
    "Ψ": r"\Psi",
    "Ω": r"\Omega",
    "«": "``",
    "»": "''",
    "—": "---",
    "–": "--",
}

_LATEX_TEXT_ESCAPES: dict[str, str] = {
    "\\": r"\textbackslash{}",
    "&": r"\&",
    "%": r"\%",
    "$": r"\$",
    "#": r"\#",
    "_": r"\_",
    "{": r"\{",
    "}": r"\}",
    "~": r"\textasciitilde{}",
    "^": r"\textasciicircum{}",
}


def _ascii_safe_fallback(ch: str) -> str:
    """Ensure any remaining non-ASCII character renders safely in ASCII pdflatex."""
    if ord(ch) <= 127:
        return ch
    return rf"\texttt{{U+{ord(ch):04X}}}"


def _escape_latex_text(text: str) -> str:
    """Escape arbitrary prose for pdflatex while rendering Unicode math symbols cleanly."""
    cleaned = re.sub(r"[\r\n]+", " ", text).strip()
    out: list[str] = []
    for ch in cleaned:
        if ch in _UNICODE_TO_LATEX_MATH:
            repl = _UNICODE_TO_LATEX_MATH[ch]
            out.append(repl if repl in {"---", "--", "``", "''"} else f"${repl}$")
        elif ch in _LATEX_TEXT_ESCAPES:
            out.append(_LATEX_TEXT_ESCAPES[ch])
        else:
            out.append(_ascii_safe_fallback(ch))
    return "".join(out)


def _format_lean_inline(code: str) -> str:
    """Format a short Lean identifier or expression safely for pdflatex (`\\texttt{...}` + math)."""
    cleaned = re.sub(r"\s+", " ", code).strip()
    if not cleaned:
        return r"\texttt{}"
    parts: list[str] = []
    tt_buf: list[str] = []

    def _flush_tt() -> None:
        if tt_buf:
            parts.append(r"\texttt{" + "".join(tt_buf) + "}")
            tt_buf.clear()

    for ch in cleaned:
        if ch in _UNICODE_TO_LATEX_MATH:
            _flush_tt()
            repl = _UNICODE_TO_LATEX_MATH[ch]
            parts.append(repl if repl in {"---", "--", "``", "''"} else f"${repl}$")
        elif ch in _LATEX_TEXT_ESCAPES:
            tt_buf.append(_LATEX_TEXT_ESCAPES[ch])
        elif ord(ch) > 127:
            _flush_tt()
            parts.append(_ascii_safe_fallback(ch))
        else:
            tt_buf.append(ch)
    _flush_tt()
    return "".join(parts)


def _safe_latex_label(node_id: str) -> str:
    slug = re.sub(r"[^A-Za-z0-9:_-]+", "_", node_id).strip("_") or "node"
    return f"p2l:{slug}"


def _safe_truncate_latex(body: str, limit: int = 420) -> str:
    """Truncate LaTeX text only at depth-0 prose boundaries outside math, braces, and environments."""
    if len(body) <= limit:
        return body
    depth = 0
    env_depth = 0
    math_mode: str | None = None
    last_safe = -1
    i = 0
    n = len(body)
    while i < n and i <= limit:
        if body[i] == "\\" and i + 1 < n:
            if body.startswith(r"\begin{", i):
                close_b = body.find("}", i + 7)
                if close_b != -1:
                    env_depth += 1
                    i = close_b + 1
                    continue
            if body.startswith(r"\end{", i):
                close_e = body.find("}", i + 5)
                if close_e != -1:
                    env_depth = max(0, env_depth - 1)
                    i = close_e + 1
                    continue
            nxt = body[i + 1]
            if math_mode is None and nxt in {"(", "["}:
                math_mode = r"\)" if nxt == "(" else r"\]"
            elif math_mode in {r"\)", r"\]"} and body[i : i + 2] == math_mode:
                math_mode = None
            i += 2
            continue
        if body[i] == "$":
            if i + 1 < n and body[i + 1] == "$":
                math_mode = None if math_mode == "$$" else ("$$" if math_mode is None else math_mode)
                i += 2
                continue
            math_mode = None if math_mode == "$" else ("$" if math_mode is None else math_mode)
            i += 1
            continue
        if body[i] == "{":
            depth += 1
        elif body[i] == "}":
            depth = max(0, depth - 1)
        elif depth == 0 and env_depth == 0 and math_mode is None and body[i].isspace():
            last_safe = i
        i += 1
    if last_safe > 40:
        return body[:last_safe].rstrip(".,;:") + "..."
    return body


def _compact_statement_prose(node: PaperNode, known_node_ids: set[str] | None = None) -> str:
    """Return a concise, pdflatex-safe statement description for the companion document."""
    body = re.sub(r"\\(?:label|uses)\{[^}]*\}", "", node.latex_body or "").strip()
    # Flatten list environments into clean inline prose so truncation never splits \begin/\end
    body = re.sub(r"\\(?:begin|end)\{(?:enumerate|itemize)\}(?:\[[^\]]*\])?", " ", body, flags=re.IGNORECASE)
    body = re.sub(r"\\item(?:\[[^\]]*\])?\s*", " ; ", body, flags=re.IGNORECASE)
    body = re.sub(r"\s+", " ", body).strip(" ;")
    if not body:
        return ""
    body = _safe_truncate_latex(body, 420)

    known = known_node_ids or set()
    ref_pat = re.compile(r"\\(?:eq|c|C|auto)?ref\{([^}]+)\}")

    def _rewrite_ref(m: re.Match[str], in_math_ctx: bool = False) -> str:
        target = m.group(1).strip()
        if target in known:
            return rf"\ref{{{_safe_latex_label(target)}}}"
        if in_math_ctx:
            safe_tok = re.sub(r"[^A-Za-z0-9_-]", "", target) or "ref"
            return rf"\mathrm{{{safe_tok}}}"
        return _format_lean_inline(target)

    # Preserve standard LaTeX math if already present; properly track $, $$, \(...\), \[...\]
    if "$" in body or r"\(" in body or r"\[" in body:
        out: list[str] = []
        math_mode: str | None = None
        i = 0
        n = len(body)
        while i < n:
            # Handle `\ref{...}` / `\eqref{...}` with math-mode awareness
            rm = ref_pat.match(body, i)
            if rm:
                out.append(_rewrite_ref(rm, in_math_ctx=(math_mode is not None)))
                i = rm.end()
                continue
            ch = body[i]
            if ch == "\\" and i + 1 < n:
                nxt = body[i + 1]
                if math_mode is None and nxt in {"(", "["}:
                    math_mode = r"\)" if nxt == "(" else r"\]"
                    out.append(body[i : i + 2])
                    i += 2
                    continue
                if math_mode in {r"\)", r"\]"} and body[i : i + 2] == math_mode:
                    math_mode = None
                    out.append(body[i : i + 2])
                    i += 2
                    continue
                out.append(body[i : i + 2])
                i += 2
                continue
            if ch == "$":
                if i + 1 < n and body[i + 1] == "$":
                    math_mode = None if math_mode == "$$" else ("$$" if math_mode is None else math_mode)
                    out.append("$$")
                    i += 2
                    continue
                math_mode = None if math_mode == "$" else ("$" if math_mode is None else math_mode)
                out.append("$")
                i += 1
                continue
            if ch in _UNICODE_TO_LATEX_MATH:
                repl = _UNICODE_TO_LATEX_MATH[ch]
                if math_mode is not None or repl in {"---", "--", "``", "''"}:
                    out.append(repl)
                else:
                    out.append(f"${repl}$")
            elif math_mode is None and ch in {"#", "%", "&"}:
                out.append("\\" + ch)
            elif ord(ch) > 127:
                out.append(_ascii_safe_fallback(ch) if math_mode is None else "?")
            else:
                out.append(ch)
            i += 1
        if math_mode is not None:
            out.append(math_mode)
        return "".join(out)

    if ref_pat.search(body):
        chunks: list[str] = []
        last = 0
        for m in ref_pat.finditer(body):
            chunks.append(_escape_latex_text(body[last : m.start()]))
            chunks.append(_rewrite_ref(m, in_math_ctx=False))
            last = m.end()
        chunks.append(_escape_latex_text(body[last:]))
        return "".join(chunks)
    return _escape_latex_text(body)


def _extract_proof_body(lean_proof: str) -> tuple[str, str]:
    """Return `(mode, body)` where `mode` is `'tactic'`, `'term'`, or `'none'`."""
    cleaned = strip_lean_comments(lean_proof).strip()
    if not cleaned:
        return "none", ""
    head = strip_lean_comments(split_declaration_head(cleaned)).strip()
    tail = cleaned[len(head) :].strip() if head and cleaned.startswith(head) else cleaned
    m_by = re.match(r"^:=\s*by\b(.*)$", tail, re.DOTALL)
    if m_by:
        return "tactic", m_by.group(1).strip()
    m_term = re.match(r"^:=(.*)$", tail, re.DOTALL)
    if m_term:
        return "term", m_term.group(1).strip()
    return "term", tail


_KIND_REF_ABBREV: dict[NodeKind, str] = {
    NodeKind.DEFINITION: "Def.",
    NodeKind.LEMMA: "Lem.",
    NodeKind.PROPOSITION: "Prop.",
    NodeKind.THEOREM: "Thm.",
    NodeKind.COROLLARY: "Cor.",
    NodeKind.PREREQUISITE: "Lem.",
}


def _typed_latex_ref(node: PaperNode) -> str:
    abbr = _KIND_REF_ABBREV.get(node.kind, "Ref.")
    return rf"{abbr}~\ref{{{_safe_latex_label(node.id)}}}"


def _find_referenced_upstream_nodes(
    expr_text: str,
    lean_name_to_node: dict[str, PaperNode],
    self_lean_name: str,
) -> list[PaperNode]:
    refs: list[PaperNode] = []
    seen: set[str] = set()
    for lname, target in lean_name_to_node.items():
        if lname == self_lean_name or not lname or target.id in seen:
            continue
        if re.search(rf"(?<![\w']){re.escape(lname)}(?![\w'])", expr_text):
            seen.add(target.id)
            refs.append(target)
    return refs


def _ref_suffix(nodes: list[PaperNode]) -> str:
    if not nodes:
        return ""
    joined = ", ".join(_typed_latex_ref(n) for n in nodes)
    return f" (using {joined})"


def _explain_tactic_line(
    raw_line: str,
    lean_name_to_node: dict[str, PaperNode],
    self_lean_name: str,
) -> str:
    """Translate one verified Lean 4 tactic line into a crisp mathematical proof step."""
    line = raw_line.strip()
    is_bullet = False
    if line.startswith("·") or line.startswith("|"):
        is_bullet = True
        line = line.lstrip("·| ").strip()
    if not line:
        return ""

    refs = _find_referenced_upstream_nodes(line, lean_name_to_node, self_lean_name)
    rsuf = _ref_suffix(refs)
    prefix = r"\textit{Subgoal:} " if is_bullet else ""

    # 1. Intermediate `have` claim
    m_have = re.match(r"^have\s+([^\s:]+)\s*(?::\s*(.+?))?\s*:=\s*(.+)$", line)
    if m_have:
        hname, hty, hrhs = m_have.group(1), (m_have.group(2) or "").strip(), m_have.group(3).strip()
        if hty:
            return (
                f"{prefix}Establish intermediate fact {_format_lean_inline(hname)} "
                f"({_format_lean_inline(hty)}) via {_format_lean_inline(hrhs)}{rsuf}."
            )
        return (
            f"{prefix}Record intermediate claim {_format_lean_inline(hname)} "
            f"from {_format_lean_inline(hrhs)}{rsuf}."
        )

    # 2. Local abbreviation `let`
    m_let = re.match(r"^let\s+([^\s:=]+)\s*:=\s*(.+)$", line)
    if m_let:
        return (
            f"{prefix}Set shorthand {_format_lean_inline(m_let.group(1))} "
            f"$:=$ {_format_lean_inline(m_let.group(2))}."
        )

    # 3. Goal splitting (`constructor`, `refine`, `split_ands`)
    if line in {"constructor", "split_ands"}:
        return f"{prefix}Split the goal into its constituent subgoals."
    m_ref = re.match(r"^refine\s+(.+)$", line)
    if m_ref:
        return (
            f"{prefix}Decompose the goal with template {_format_lean_inline(m_ref.group(1))}{rsuf}."
        )

    # 4. Definition unfolding
    m_unf = re.match(r"^unfold\s+(.+)$", line)
    if m_unf:
        return f"{prefix}Expand definition(s) {_format_lean_inline(m_unf.group(1))}{rsuf}."

    # 5. Rewriting / simplification
    m_rw = re.match(r"^(?:rw|erw)\s*\[(.+)\](?:\s+at\s+(.+))?$", line)
    if m_rw:
        at_part = f" in {_format_lean_inline(m_rw.group(2))}" if m_rw.group(2) else ""
        return (
            f"{prefix}Rewrite{at_part} using {_format_lean_inline(m_rw.group(1))}{rsuf}."
        )
    m_fsimp = re.match(r"^field_simp(?:\s+at\s+(.+))?$", line)
    if m_fsimp:
        at_part = f" in {_format_lean_inline(m_fsimp.group(1))}" if m_fsimp.group(1) else ""
        return f"{prefix}Clear nonzero denominators{at_part} (\\texttt{{field\\_simp}})."
    m_simp = re.match(r"^(?:d?simp(?:\s+only)?)\s*(?:\[(.+)\])?(?:\s+at\s+(.+))?$", line)
    if m_simp:
        rules = f" using {_format_lean_inline(m_simp.group(1))}" if m_simp.group(1) else ""
        at_part = f" in {_format_lean_inline(m_simp.group(2))}" if m_simp.group(2) else ""
        return f"{prefix}Simplify{at_part}{rules} (\\texttt{{simp}}){rsuf}."

    # 6. Direct application / closure
    m_exact = re.match(r"^exact\s+(.+)$", line)
    if m_exact:
        return f"{prefix}Conclude directly from {_format_lean_inline(m_exact.group(1))}{rsuf}."
    m_apply = re.match(r"^apply\s+(.+)$", line)
    if m_apply:
        return f"{prefix}Reduce the goal by applying {_format_lean_inline(m_apply.group(1))}{rsuf}."

    # 7. Introductions & structural decomposition
    m_intro = re.match(r"^(?:r?intro|intros)\s+(.+)$", line)
    if m_intro:
        return f"{prefix}Introduce {_format_lean_inline(m_intro.group(1))}."
    m_obt = re.match(r"^(?:obtain|rcases)\s+(.+)$", line)
    if m_obt:
        return f"{prefix}Unpack witness/structure via {_format_lean_inline(m_obt.group(1))}{rsuf}."
    m_ind = re.match(r"^(?:induction|cases)\s+(.+)$", line)
    if m_ind:
        return f"{prefix}Proceed by structural case analysis/induction on {_format_lean_inline(m_ind.group(1))}."

    # 8. Decision procedures & algebraic closers
    m_grind = re.match(r"^grind(?:\s*\[(.+)\])?$", line)
    if m_grind:
        detail_parts = [r"\texttt{grind}"]
        if m_grind.group(1):
            detail_parts.append(f"unfolding {_format_lean_inline(m_grind.group(1))}")
        if refs:
            detail_parts.append("using " + ", ".join(_typed_latex_ref(n) for n in refs))
        return f"{prefix}Close automatically via congruence and algebraic decision procedure ({'; '.join(detail_parts)})."
    tactic_explanations: dict[str, str] = {
        "ring": r"Close by commutative ring polynomial normalization (\texttt{ring}).",
        "ring_nf": r"Normalize polynomial expressions (\texttt{ring\_nf}).",
        "linarith": r"Close by linear arithmetic over the hypotheses (\texttt{linarith}).",
        "nlinarith": r"Close by nonlinear real arithmetic (\texttt{nlinarith}).",
        "omega": r"Close by Presburger integer/natural arithmetic (\texttt{omega}).",
        "positivity": r"Close by sign/positivity analysis (\texttt{positivity}).",
        "norm_num": r"Close by exact numerical evaluation (\texttt{norm\_num}).",
        "decide": r"Close by decidable computation (\texttt{decide}).",
        "rfl": r"Immediate by definitional equality (\texttt{rfl}).",
        "trivial": r"Immediate by triviality (\texttt{trivial}).",
        "infer_instance": r"Resolved automatically via Lean typeclass synthesis (\texttt{infer\_instance}).",
        "tauto": r"Close by propositional tautology checking (\texttt{tauto}).",
        "aesop": r"Close by automated tableau search (\texttt{aesop}).",
    }
    first_tok = line.split()[0]
    if first_tok in tactic_explanations:
        return f"{prefix}{tactic_explanations[first_tok]}{rsuf}"

    return f"{prefix}Apply Lean step {_format_lean_inline(line)}{rsuf}."


def _summarize_lean_proof_logic(
    node: PaperNode,
    lean_name_to_node: dict[str, PaperNode],
) -> list[str]:
    """Produce concise, human-readable proof-logic steps from a verified Lean proof."""
    mode, body = _extract_proof_body(node.lean_proof)
    if mode == "none" or not body:
        if node.status in {NodeStatus.ESCALATED, NodeStatus.FAILED}:
            reason = _escape_latex_text(node.escalation_reason or node.status.value)
            return [f"Open / not yet verified in Lean ({reason})."]
        return ["Proof not yet formalized."]

    if mode == "term":
        refs = _find_referenced_upstream_nodes(body, lean_name_to_node, node.lean_name)
        rsuf = _ref_suffix(refs)
        if body == "rfl":
            return [r"Immediate by definitional equality (\texttt{rfl})."]
        if body == "trivial":
            return [r"Immediate (\texttt{trivial})."]
        return [f"Direct term proof: {_format_lean_inline(body)}{rsuf}."]

    steps: list[str] = []
    for raw_ln in body.splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        explained = _explain_tactic_line(s, lean_name_to_node, node.lean_name)
        if explained:
            steps.append(explained)
    return steps or [f"Verified in Lean via {_format_lean_inline(body)}."]


def _summarize_definition_spec(node: PaperNode) -> str:
    """Summarize a `def`, `abbrev`, or `structure` declaration concisely for the companion doc."""
    cleaned = strip_lean_comments(node.lean_spec).strip()
    if not cleaned:
        return ""
    if re.match(r"^\s*(?:(?:noncomputable|private|protected)\s+)*structure\b", cleaned):
        lines = [ln.strip() for ln in cleaned.splitlines() if ln.strip()]
        header = lines[0]
        fields = [ln for ln in lines[1:] if ":" in ln]
        field_items = "; ".join(_format_lean_inline(f) for f in fields[:6])
        if len(fields) > 6:
            field_items += "; \\dots"
        return (
            f"Lean structure {_format_lean_inline(header)}"
            + (f" with fields: {field_items}." if field_items else ".")
        )
    return f"Lean definition: {_format_lean_inline(cleaned)}."


def export_companion_latex(
    dag: PaperDAG,
    output_path: Path,
    verification: VerificationReport | None = None,
) -> Path:
    """Export a short, precise companion LaTeX document (`proof_companion.tex`) explaining proof logic."""
    _safe_ensure_dir(output_path.parent)

    lean_name_to_node: dict[str, PaperNode] = {}
    for nid in dag.topological_order:
        n = dag.nodes[nid]
        if n.lean_name:
            lean_name_to_node[n.lean_name] = n

    def_nodes = [
        dag.nodes[nid] for nid in dag.topological_order if dag.nodes[nid].kind == NodeKind.DEFINITION
    ]
    claim_nodes = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].kind not in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}
    ]
    proved_count = sum(
        1 for n in claim_nodes if n.status in {NodeStatus.PROVED, NodeStatus.VERIFIED}
    )
    total_loc = sum(n.proof_lines_after_min for n in claim_nodes if n.proof_lines_after_min > 0)

    if verification is not None and verification.accepted:
        verdict_str = r"\textbf{Accepted} (Lean 4 kernel verified, 0 \texttt{sorry})"
    elif verification is not None:
        verdict_str = r"\textbf{Not yet accepted} (see \texttt{AUDIT\_REPORT.md})"
    else:
        verdict_str = r"Pending Stage~6 kernel verification"

    if verification is not None and verification.axioms_used:
        axioms_str = ", ".join(_format_lean_inline(a) for a in verification.axioms_used)
    elif verification is not None and (verification.comparator_ok or verification.check_ok):
        axioms_str = r"none (purely constructive)"
    else:
        axioms_str = r"not checked"

    lines: list[str] = [
        r"\documentclass[11pt]{article}",
        r"\usepackage[margin=1in]{geometry}",
        r"\usepackage{amsmath,amssymb,amsthm}",
        r"\usepackage{booktabs}",
        r"\usepackage[colorlinks=true,linkcolor=blue,urlcolor=blue]{hyperref}",
        "",
        r"\theoremstyle{plain}",
        r"\newtheorem{theorem}{Theorem}",
        r"\newtheorem{lemma}[theorem]{Lemma}",
        r"\newtheorem{proposition}[theorem]{Proposition}",
        r"\newtheorem{corollary}[theorem]{Corollary}",
        r"\theoremstyle{definition}",
        r"\newtheorem{definition}{Definition}",
        "",
        rf"\title{{Proof Logic Companion: {_escape_latex_text(dag.title)}}}",
        r"\author{Auto-generated alongside \texttt{Specs/Defs.lean} and \texttt{Proofs/Solution.lean}}",
        r"\date{}",
        "",
        r"\begin{document}",
        r"\maketitle",
        "",
        r"\section{Overview and Dependency Roadmap}",
        (
            f"This companion note summarizes the logical structure of the Lean~4 formalization "
            f"for \\emph{{{_escape_latex_text(dag.title)}}} "
            f"({len(def_nodes)} definition(s), {proved_count}/{len(claim_nodes)} proved claim(s)"
            + (f", {total_loc} total Lean proof line(s)" if total_loc > 0 else "")
            + f"). Verification status: {verdict_str}."
        ),
        "",
    ]

    if dag.standing_assumptions:
        lines.append(r"\paragraph{Standing assumptions.}")
        lines.append(r"\begin{itemize}")
        for assump in dag.standing_assumptions:
            lines.append(rf"  \item {_escape_latex_text(assump)}")
        lines.append(r"\end{itemize}")
        lines.append("")

    if claim_nodes or def_nodes:
        lines.extend(
            [
                r"\begin{center}",
                r"\small",
                r"\begin{tabular}{lllll}",
                r"\toprule",
                r"Result & Lean Declaration & Uses & Proof Tier & LOC \\",
                r"\midrule",
            ]
        )
        for n in [*def_nodes, *claim_nodes]:
            lbl = _safe_latex_label(n.id)
            kind_tag = n.kind.value.capitalize()
            # Combine explicit DAG dependencies + symbols referenced inside the Lean proof/spec
            dep_nodes: list[PaperNode] = []
            seen_deps: set[str] = set()
            for d in n.dependencies:
                if d in dag.nodes and d not in seen_deps:
                    seen_deps.add(d)
                    dep_nodes.append(dag.nodes[d])
            for dn in _find_referenced_upstream_nodes(
                n.lean_spec + "\n" + n.lean_proof, lean_name_to_node, n.lean_name
            ):
                if dn.id not in seen_deps:
                    seen_deps.add(dn.id)
                    dep_nodes.append(dn)
            uses_str = ", ".join(_typed_latex_ref(dn) for dn in dep_nodes) if dep_nodes else "---"
            tier_str = _escape_latex_text(n.proved_by_tier) if n.proved_by_tier else (
                "definition" if n.kind == NodeKind.DEFINITION else _escape_latex_text(n.status.value)
            )
            loc_str = str(n.proof_lines_after_min) if n.proof_lines_after_min > 0 else "---"
            lines.append(
                rf"{kind_tag}~\ref{{{lbl}}} & {_format_lean_inline(n.lean_name or n.id)} "
                rf"& {uses_str} & {tier_str} & {loc_str} \\"
            )
        lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{center}", ""])

    if def_nodes:
        lines.extend([r"\section{Core Definitions (\texttt{Specs/Defs.lean})}", ""])
        for n in def_nodes:
            lbl = _safe_latex_label(n.id)
            title_opt = _escape_latex_text(n.title).replace("]", "{]}") if n.title and n.title != n.id else ""
            header_opt = f"[{title_opt}]" if title_opt else ""
            lines.append(rf"\begin{{definition}}{header_opt}\label{{{lbl}}}")
            body_parts: list[str] = []
            prose = _compact_statement_prose(n, known_node_ids=set(dag.nodes.keys()))
            if prose:
                body_parts.append(prose)
            def_sum = _summarize_definition_spec(n)
            if def_sum:
                body_parts.append(def_sum)
            if n.sanity_checks:
                body_parts.append(
                    rf"\textit{{Grounding:}} {len(n.sanity_checks)} compiled sanity check(s) in \texttt{{Specs/Sanity.lean}}."
                )
            for idx_p, part in enumerate(body_parts):
                lines.append(part if idx_p == 0 else r"\par\noindent " + part)
            lines.append(r"\end{definition}")
            lines.append("")

    if claim_nodes:
        lines.extend([r"\section{Proof Logic Walkthrough (\texttt{Proofs/Solution.lean})}", ""])
        env_for_kind: dict[NodeKind, str] = {
            NodeKind.THEOREM: "theorem",
            NodeKind.LEMMA: "lemma",
            NodeKind.PROPOSITION: "proposition",
            NodeKind.COROLLARY: "corollary",
            NodeKind.PREREQUISITE: "lemma",
        }
        for n in claim_nodes:
            env = env_for_kind.get(n.kind, "lemma")
            lbl = _safe_latex_label(n.id)
            title_opt = _escape_latex_text(n.title).replace("]", "{]}") if n.title and n.title != n.id else ""
            header_opt = f"[{title_opt}]" if title_opt else ""
            lines.append(rf"\begin{{{env}}}{header_opt}\label{{{lbl}}}")
            claim_parts: list[str] = []
            prose = _compact_statement_prose(n, known_node_ids=set(dag.nodes.keys()))
            if prose:
                claim_parts.append(prose)
            head = strip_lean_comments(split_declaration_head(n.lean_spec)).strip()
            if head:
                claim_parts.append(r"\textit{Lean statement:} " + _format_lean_inline(head) + ".")
            # Collect upstream DAG links + clean Mathlib/library hints
            dep_nodes = []
            seen_deps = set()
            for d in n.dependencies:
                if d in dag.nodes and d not in seen_deps:
                    seen_deps.add(d)
                    dep_nodes.append(dag.nodes[d])
            for dn in _find_referenced_upstream_nodes(
                n.lean_spec + "\n" + n.lean_proof, lean_name_to_node, n.lean_name
            ):
                if dn.id not in seen_deps:
                    seen_deps.add(dn.id)
                    dep_nodes.append(dn)
            clean_hits = [h for h in (*n.imported_from, *n.library_hits) if h.axioms_clean]
            dep_bits: list[str] = []
            if dep_nodes:
                dep_bits.append("upstream " + ", ".join(_typed_latex_ref(dn) for dn in dep_nodes))
            if clean_hits:
                seen_h: set[str] = set()
                h_strs: list[str] = []
                for h in clean_hits:
                    key = f"{h.library}:{h.declaration_name}"
                    if key not in seen_h:
                        seen_h.add(key)
                        h_strs.append(_format_lean_inline(h.declaration_name))
                dep_bits.append("library " + ", ".join(h_strs[:4]))
            if dep_bits:
                claim_parts.append(r"\textit{Dependencies:} " + "; ".join(dep_bits) + ".")
            for idx_p, part in enumerate(claim_parts):
                lines.append(part if idx_p == 0 else r"\par\noindent " + part)
            lines.append(rf"\end{{{env}}}")

            steps = _summarize_lean_proof_logic(n, lean_name_to_node)
            lines.append(r"\begin{proof}")
            if len(steps) == 1:
                lines.append(steps[0])
            else:
                lines.append(r"\begin{enumerate}")
                for st in steps:
                    lines.append(rf"  \item {st}")
                lines.append(r"\end{enumerate}")
            lines.append(r"\end{proof}")
            lines.append("")

    lines.extend(
        [
            r"\section{Verification and Axiom Footprint}",
            r"\begin{itemize}",
            rf"  \item \textbf{{Verdict:}} {verdict_str}.",
            rf"  \item \textbf{{Axioms used:}} {axioms_str}.",
            rf"  \item \textbf{{Synchronized files:}} \texttt{{Specs/Defs.lean}}, \texttt{{Specs/Challenge.lean}}, \texttt{{Proofs/Solution.lean}}, and \texttt{{AUDIT\_REPORT.md}}.",
            r"\end{itemize}",
            "",
            r"\end{document}",
            "",
        ]
    )

    safe_write_text(output_path, "\n".join(lines), output_path.parent)
    return output_path


def _yaml_quote(value: str) -> str:
    """Safely double-quote a scalar string for YAML 1.2 (escapes all control chars via json.dumps)."""
    cleaned = re.sub(r"[\r\n]+", " ", value).strip()
    return json.dumps(cleaned, ensure_ascii=False)


_NUMERIC_CELL_RE = re.compile(r"^-?\d+(?:\.\d+)?%?$")


def _sanitize_csv_cell(val: object) -> object:
    """Neutralize spreadsheet formula injection (`=`, `+`, `-`, `@`, `\\t`, `\\r`) on non-numeric cells."""
    if not isinstance(val, str) or not val:
        return val
    if val[0] in {"=", "+", "-", "@", "\t", "\r"} and not _NUMERIC_CELL_RE.fullmatch(val):
        return "'" + val
    return val


def _csv_text(headers: list[str], rows: list[list[object]]) -> str:
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(headers)
    for row in rows:
        writer.writerow([_sanitize_csv_cell(cell) for cell in row])
    return buf.getvalue()


def export_palomar_manifest(
    dag: PaperDAG,
    config: PipelineConfig,
    verification: VerificationReport | None,
    output_path: Path,
) -> Path:
    """Export a Palomar-registry-compatible `formalization.yaml` metadata & disclosure manifest."""
    _safe_ensure_dir(output_path.parent)
    claims = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].kind not in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}
    ]
    defs = [
        dag.nodes[nid] for nid in dag.topological_order if dag.nodes[nid].kind == NodeKind.DEFINITION
    ]
    axioms = verification.axioms_used if verification else []
    kernels = verification.kernel_verdicts if verification else {}
    accepted = bool(verification and verification.accepted)
    open_diffs = [
        (n.id, diff)
        for n in dag.nodes.values()
        for diff in n.catalog.openly_stated_differences
    ]
    standing_faults = [f for f in dag.known_faults if not f.repaired]
    ai_assisted = (
        config.prover_backend != "symbolic_only"
        or any(n.proved_by_tier.startswith("Tier2:") for n in claims)
    )

    lines: list[str] = [
        "# Palomar-compatible Lean 4 formalization manifest (auto-generated by paper2lean)",
        "schema_version: 1",
        f"title: {_yaml_quote(dag.title)}",
        f"source_paper: {_yaml_quote(dag.source_path)}",
        "toolchain:",
        f"  lean: {_yaml_quote(config.lean_toolchain)}",
        f"  use_mathlib: {'true' if config.use_mathlib else 'false'}",
        f"  mathlib_rev: {_yaml_quote(config.mathlib_rev if config.use_mathlib else '')}",
        "verification:",
        f"  accepted: {'true' if accepted else 'false'}",
        f"  sandboxed: {'true' if (verification and verification.sandboxed) else 'false'}",
        "  axioms_used:",
    ]
    if axioms:
        for ax in axioms:
            lines.append(f"    - {_yaml_quote(ax)}")
    else:
        lines.append("    []")
    lines.append("  kernels:")
    if kernels:
        for kname, kverdict in sorted(kernels.items()):
            lines.append(f"    {_yaml_quote(kname)}: {_yaml_quote(kverdict)}")
    else:
        lines.append('    "lean4_primary": "not_run"')

    lines.extend(
        [
            "disclosures:",
            f"  ai_assisted: {'true' if ai_assisted else 'false'}",
            f"  prover_backend: {_yaml_quote(config.prover_backend)}",
            f"  definitions_count: {len(defs)}",
            f"  claims_count: {len(claims)}",
            f"  standing_faults_count: {len(standing_faults)}",
            f"  openly_stated_differences_count: {len(open_diffs)}",
            "headline_results:",
        ]
    )
    if claims:
        for n in claims:
            lines.extend(
                [
                    f"  - id: {_yaml_quote(n.id)}",
                    f"    kind: {_yaml_quote(n.kind.value)}",
                    f"    lean_declaration: {_yaml_quote(n.lean_name)}",
                    f"    is_conjecture: {'true' if n.is_conjecture else 'false'}",
                    f"    status: {_yaml_quote(n.status.value)}",
                    f"    faithfulness_score: {n.faithfulness_score:.4f}",
                    f"    proof_credited: {'true' if n.proof_credited else 'false'}",
                ]
            )
    else:
        lines.append("  []")

    lines.append("openly_stated_differences:")
    if open_diffs:
        for nid, diff in open_diffs:
            lines.append(f"  - node_id: {_yaml_quote(nid)}")
            lines.append(f"    difference: {_yaml_quote(diff)}")
    else:
        lines.append("  []")

    lines.append("")
    safe_write_text(output_path, "\n".join(lines), output_path.parent)
    return output_path


def export_golden_library_bundle(
    dag: PaperDAG,
    workspace_dir: Path,
    config: PipelineConfig,
    verification: VerificationReport | None = None,
    ballooning: list[BallooningFinding] | None = None,
    bridge_orders: list[BridgeWorkOrder] | None = None,
) -> dict[str, Path]:
    """Export Golden-Library audit, pinnacle, readback, conventions, and Palomar files."""
    written: dict[str, Path] = {}

    # 1. Palomar-compatible `formalization.yaml`
    written["formalization_yaml"] = export_palomar_manifest(
        dag, config, verification, workspace_dir / "formalization.yaml"
    )

    # 2. `pinnacles/results.csv`, `pinnacles/axioms.csv`, `pinnacles/openly-stated-differences.csv`
    pinnacles_dir = workspace_dir / "pinnacles"
    _safe_ensure_dir(pinnacles_dir, workspace_dir)
    axioms_str = ";".join(verification.axioms_used) if (verification and verification.axioms_used) else ""
    result_rows: list[list[object]] = []
    axiom_rows: list[list[object]] = []
    diff_rows: list[list[object]] = []

    for nid in dag.topological_order:
        n = dag.nodes[nid]
        if n.kind == NodeKind.ASSUMPTION:
            continue
        spec_file = "Specs/Defs.lean" if n.kind == NodeKind.DEFINITION else "Specs/Challenge.lean"
        proof_file = (
            "" if (n.kind == NodeKind.DEFINITION or n.is_conjecture) else "Proofs/Solution.lean"
        )
        list_bucket = "finished" if n.proof_credited else "needs_attention"
        result_rows.append(
            [
                n.id,
                n.kind.value,
                n.lean_name,
                spec_file,
                proof_file,
                "Specs/Sanity.lean" if n.sanity_checks else "",
                f"{n.faithfulness_score * 100:.1f}%",
                "true" if n.is_conjecture else "false",
                n.status.value,
                list_bucket,
                axioms_str if n.status == NodeStatus.VERIFIED else "",
            ]
        )
        if n.kind != NodeKind.DEFINITION:
            axiom_rows.append(
                [
                    n.id,
                    n.lean_name,
                    n.status.value,
                    axioms_str if n.status == NodeStatus.VERIFIED else "",
                    "true" if (verification and verification.accepted) else "false",
                ]
            )
        for diff in n.catalog.openly_stated_differences:
            diff_rows.append([n.id, n.lean_name, n.catalog.source_citation, diff])

    res_csv = pinnacles_dir / "results.csv"
    safe_write_text(
        res_csv,
        _csv_text(
            [
                "node_id",
                "kind",
                "lean_name",
                "statement_file",
                "proof_file",
                "sanity_file",
                "faithfulness_score",
                "is_conjecture",
                "status",
                "list_status",
                "axioms",
            ],
            result_rows,
        ),
        pinnacles_dir,
    )
    written["pinnacles_results_csv"] = res_csv

    ax_csv = pinnacles_dir / "axioms.csv"
    safe_write_text(
        ax_csv,
        _csv_text(["node_id", "lean_name", "status", "axioms_used", "verification_accepted"], axiom_rows),
        pinnacles_dir,
    )
    written["pinnacles_axioms_csv"] = ax_csv

    diff_csv = pinnacles_dir / "openly-stated-differences.csv"
    safe_write_text(
        diff_csv,
        _csv_text(["node_id", "lean_name", "source_citation", "difference"], diff_rows),
        pinnacles_dir,
    )
    written["pinnacles_differences_csv"] = diff_csv

    # 3. `audit/known-faults.csv`, `audit/ballooning-scan.csv`, `audit/bridge-work-orders.csv`, `audit/decision_cards.json`
    audit_dir = workspace_dir / "audit"
    _safe_ensure_dir(audit_dir, workspace_dir)
    fault_rows = [
        [
            f.node_id,
            f.severity.value,
            f.code,
            f.message,
            f.source_ref,
            "true" if f.repaired else "false",
            f.declaration_sha256,
        ]
        for f in dag.known_faults
    ]
    faults_csv = audit_dir / "known-faults.csv"
    safe_write_text(
        faults_csv,
        _csv_text(
            ["node_id", "severity", "code", "message", "source_ref", "repaired", "declaration_sha256"],
            fault_rows,
        ),
        audit_dir,
    )
    written["audit_known_faults_csv"] = faults_csv

    bal_rows = [
        [
            b.node_id,
            b.lean_name,
            b.proof_lines,
            ";".join(b.inline_defs),
            ";".join(b.inline_lemmas),
            "true" if b.flagged else "false",
            b.recommendation,
        ]
        for b in (ballooning or [])
    ]
    bal_csv = audit_dir / "ballooning-scan.csv"
    safe_write_text(
        bal_csv,
        _csv_text(
            ["node_id", "lean_name", "proof_lines", "inline_defs", "inline_lemmas", "flagged", "recommendation"],
            bal_rows,
        ),
        audit_dir,
    )
    written["audit_ballooning_csv"] = bal_csv

    bridge_rows = [
        [
            o.node_id,
            o.lean_name,
            o.overlaps_with,
            o.overlap_kind,
            f"{o.similarity:.3f}",
            o.recommendation,
        ]
        for o in (bridge_orders or [])
    ]
    bridge_csv = audit_dir / "bridge-work-orders.csv"
    safe_write_text(
        bridge_csv,
        _csv_text(
            ["node_id", "lean_name", "overlaps_with", "overlap_kind", "similarity", "recommendation"],
            bridge_rows,
        ),
        audit_dir,
    )
    written["audit_bridge_csv"] = bridge_csv

    cards_json = audit_dir / "decision_cards.json"
    safe_write_text(
        cards_json,
        json.dumps([c.to_dict() for c in dag.decision_cards], indent=2) + "\n",
        audit_dir,
    )
    written["audit_decision_cards_json"] = cards_json

    # 4. `english/readbacks.md` (Lean-to-English semantic readback archive)
    english_dir = workspace_dir / "english"
    _safe_ensure_dir(english_dir, workspace_dir)
    rb_lines = [
        f"# Semantic Readbacks: {_escape_md_cell(dag.title)}",
        "",
        "Independent Lean-to-English statement readbacks and clause dossiers for human review.",
        "",
    ]
    for nid in dag.topological_order:
        n = dag.nodes[nid]
        if n.kind == NodeKind.ASSUMPTION:
            continue
        rb_lines.append(
            f"## `{_escape_md_cell(n.id)}` (`{_escape_md_cell(n.lean_name)}`, {n.kind.value}, faithfulness={n.faithfulness_score * 100:.1f}%)"
        )
        if n.catalog.readback_english.strip():
            rb_lines.append(f"- **Readback:** {_escape_md_cell(n.catalog.readback_english)}")
        elif n.latex_body.strip():
            rb_lines.append(f"- **Source statement:** {_escape_md_cell(n.latex_body[:400])}")
        if n.catalog.clauses:
            rb_lines.append("- **Clauses:**")
            for cl in n.catalog.clauses:
                rb_lines.append(f"  - {_escape_md_cell(cl)}")
        if n.catalog.openly_stated_differences:
            rb_lines.append("- **Openly stated differences:**")
            for diff in n.catalog.openly_stated_differences:
                rb_lines.append(f"  - {_escape_md_cell(diff)}")
        rb_lines.append("")
    rb_path = english_dir / "readbacks.md"
    safe_write_text(rb_path, "\n".join(rb_lines), english_dir)
    written["english_readbacks_md"] = rb_path

    # 5. `docs/conventions.md`
    docs_dir = workspace_dir / "docs"
    _safe_ensure_dir(docs_dir, workspace_dir)
    conv_lines = [
        f"# Conventions: {_escape_md_cell(dag.title)}",
        "",
        "Standing assumptions, normalizations, and interpretation choices fixed across this formalization.",
        "",
    ]
    idx = 1
    seen_conv: set[str] = set()
    for a in dag.standing_assumptions:
        if a not in seen_conv:
            seen_conv.add(a)
            conv_lines.append(f"{idx}. {_escape_md_cell(a)}")
            idx += 1
    for nid in dag.topological_order:
        n = dag.nodes[nid]
        for c in n.catalog.conventions:
            if c not in seen_conv:
                seen_conv.add(c)
                conv_lines.append(f"{idx}. (`{_escape_md_cell(nid)}`) {_escape_md_cell(c)}")
                idx += 1
    if idx == 1:
        conv_lines.append("*(No explicit standing assumptions or special conventions recorded.)*")
    conv_lines.append("")
    conv_path = docs_dir / "conventions.md"
    safe_write_text(conv_path, "\n".join(conv_lines), docs_dir)
    written["docs_conventions_md"] = conv_path

    return written
