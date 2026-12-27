"""Golden-Library Cataloger & Anti-Drift Faithfulness Scoring.

Implements the Cataloger role and Conductor faithfulness scoring from
"Tools for building a golden library for all of mathematics" (Jordan & Anthropic, 2026):
  - Decomposes source LaTeX statements into atomic clauses and recorded conventions
    without reading authored Lean proofs.
  - Detects degenerate examples (Unit, PUnit, Empty, Fin 0, constant-zero witnesses)
    that mask uninhabitable structures or vacuous definitions.
  - Computes a 0%–100% faithfulness score for every definition and theorem statement
    capped by `min` over all upstream dependencies, and grants `proof_credited` only
    when both kernel verification and upstream statement fidelity pass with zero
    standing critical/major/comparison_owed faults and zero post-audit drift.
"""

from __future__ import annotations

import hashlib
import re
from typing import Any

from .lean_syntax import split_declaration_head, strip_lean_comments
from .models import (
    CatalogEntry,
    FaultSeverity,
    NodeKind,
    NodeStatus,
    PaperDAG,
    PaperNode,
)

_ITEM_SPLIT_RE = re.compile(r"\\item(?:\[[^\]]*\])?\s*", re.IGNORECASE)
_CONVENTION_HINT_RE = re.compile(
    r"(?:^|[.;\n])\s*([^.;\n]*(?:\bconvention\b|\bwe\s+denote\b|\bdenote\s+by\b|\bnormalize|\boriented|\bindexed\s+from|\bthroughout\b|\bstanding\s+assumption)[^.;\n]*)",
    re.IGNORECASE,
)

# Degenerate witness patterns that can trivially satisfy vacuously broken structures
_DEGENERATE_EXAMPLE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("trivial `Unit` / `PUnit` carrier", re.compile(r"\b(?:Unit|PUnit)\b")),
    ("empty carrier (`Empty` / `PEmpty` / `Fin 0`)", re.compile(r"\b(?:Empty|PEmpty)\b|\bFin\s+0\b")),
    (
        "empty set witness (`⟨∅, ...⟩` / `⟨Set.empty, ...⟩`)",
        re.compile(r"⟨\s*(?:∅|(?:Set|Finset)\.empty\b)"),
    ),
    ("constant-zero witness map (`fun _ => 0`)", re.compile(r"\bfun\s+(?:_\s+)+=>\s*0\b")),
    ("trivial tautology (`True` / `0 = 0` / `1 = 1`)", re.compile(r":\s*(?:True|0\s*=\s*0|1\s*=\s*1)\s*:=")),
]


def spec_content_sha256(lean_spec: str) -> str:
    """Stable SHA-256 digest of a comment-stripped Lean declaration specification."""
    norm = re.sub(r"\s+", " ", strip_lean_comments(lean_spec or "")).strip()
    return hashlib.sha256(norm.encode("utf-8")).hexdigest()


def detect_degenerate_example(check_code: str) -> str | None:
    """Return a diagnostic reason if a witness/example appears degenerate, else None."""
    cleaned = strip_lean_comments(check_code or "").strip()
    if not cleaned:
        return "empty witness"
    for label, pat in _DEGENERATE_EXAMPLE_PATTERNS:
        if pat.search(cleaned):
            return label
    return None


def extract_clauses_from_latex(latex_body: str) -> list[str]:
    """Split a LaTeX statement into atomic, independently auditable clauses."""
    raw = re.sub(r"\\(?:label|uses)\{[^}]*\}", "", latex_body or "").strip()
    if not raw:
        return []
    # 1. Enumerated / itemized statements: split cleanly on `\item`
    if _ITEM_SPLIT_RE.search(raw):
        parts = _ITEM_SPLIT_RE.split(raw)
        clauses = [re.sub(r"\s+", " ", p).strip(" ;,.") for p in parts if p.strip()]
        # Strip surrounding \begin{enumerate}/\end{enumerate} boilerplate
        cleaned_clauses: list[str] = []
        for c in clauses:
            c = re.sub(r"\\(?:begin|end)\{(?:enumerate|itemize)\}(?:\[[^\]]*\])?", "", c).strip()
            if len(c) >= 6:
                cleaned_clauses.append(c)
        if cleaned_clauses:
            return cleaned_clauses[:12]

    # 2. Prose statements: split on sentence boundaries (`; ` or `. ` followed by capital/math)
    norm = re.sub(r"\s+", " ", raw)
    chunks = re.split(r"(?<=[.;])\s+(?=[A-Z$\\])", norm)
    out = [c.strip() for c in chunks if len(c.strip()) >= 6]
    return out[:12] if out else [norm]


def extract_catalog_for_node(node: PaperNode, dag: PaperDAG) -> CatalogEntry:
    """Populate a node's `CatalogEntry` from source LaTeX metadata (never reading `lean_proof`)."""
    cat = node.catalog
    if not cat.clauses:
        cat.clauses = extract_clauses_from_latex(node.latex_body)

    if not cat.conventions:
        convs: list[str] = []
        for a in dag.standing_assumptions:
            if a not in convs:
                convs.append(a)
        for m in _CONVENTION_HINT_RE.finditer(node.latex_body or ""):
            snippet = re.sub(r"\s+", " ", m.group(1)).strip()
            if snippet and snippet not in convs:
                convs.append(snippet)
        cat.conventions = convs

    if not cat.test_facts and node.sanity_checks:
        cat.test_facts = list(dict.fromkeys(c.strip() for c in node.sanity_checks if c.strip()))

    if not cat.source_citation and node.cited_prerequisites:
        cat.source_citation = ", ".join(node.cited_prerequisites)

    return cat


def catalog_dag(dag: PaperDAG) -> int:
    """Run the Cataloger across all non-assumption nodes in `dag`; returns cataloged node count."""
    count = 0
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION:
            continue
        extract_catalog_for_node(node, dag)
        count += 1
    return count


def compute_faithfulness_scores(
    dag: PaperDAG,
    referee_metrics: dict[str, dict[str, Any]] | None = None,
    faithfulness_threshold: float = 0.70,
) -> dict[str, float]:
    """Compute 0.0–1.0 faithfulness scores capped by `min` over upstream dependencies.

    Implements the anti-drift Conductor formula:
      own_score = 0.40 * test_pass_ratio
                + 0.35 * planted_error_catch_ratio
                + 0.25 * readback_agreement_ratio
      node.faithfulness_score = min(own_score, min(dep.faithfulness_score for dep in deps))

    Proof credit (`node.proof_credited`) is granted separately and ONLY when:
      - `not node.is_conjecture`
      - `node.status == NodeStatus.VERIFIED`
      - `node.faithfulness_score >= faithfulness_threshold`
      - no standing (`repaired=False`) `critical`, `major`, or `comparison_owed` fault on
        this node or any transitive upstream dependency
      - no post-audit spec drift (`spec_sha256_at_audit` matches current spec when recorded)
    """
    metrics = referee_metrics or {}
    blocking_severities = {
        FaultSeverity.CRITICAL,
        FaultSeverity.MAJOR,
        FaultSeverity.COMPARISON_OWED,
    }
    directly_blocked: set[str] = {
        f.node_id
        for f in dag.known_faults
        if not f.repaired and f.severity in blocking_severities
    }

    # Build effective dependency map combining LaTeX DAG edges AND actual Lean symbol references
    # inside `lean_spec` + `lean_proof` so a faulty definition always caps/blocks every theorem using it.
    lean_name_to_id: dict[str, str] = {
        dag.nodes[nid].lean_name: nid
        for nid in dag.topological_order
        if dag.nodes[nid].lean_name
    }
    effective_deps: dict[str, list[str]] = {}
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        deps: list[str] = [d for d in node.dependencies if d in dag.nodes and d != nid]
        code_blob = strip_lean_comments((node.lean_spec or "") + "\n" + (node.lean_proof or ""))
        if code_blob:
            for lname, dep_id in lean_name_to_id.items():
                if dep_id == nid or dep_id in deps:
                    continue
                if re.search(rf"(?<![\w']){re.escape(lname)}(?![\w'])", code_blob):
                    deps.append(dep_id)
        effective_deps[nid] = deps

    own_scores: dict[str, float] = {}
    drifted_nodes: set[str] = set()

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION:
            own_scores[nid] = 1.0
            continue

        m = metrics.get(nid, {})
        has_spec = bool(node.lean_spec.strip())
        if not has_spec:
            own_score = 0.0
        else:
            # 1. Test ratio (40%): public + held-back tests (NEVER credit unexecuted held_back_tests!)
            tests_total = int(
                m.get("tests_total", len(node.sanity_checks) + len(node.catalog.held_back_tests))
            )
            if "tests_passed" in m:
                tests_passed = int(m["tests_passed"])
                test_ratio = (tests_passed / tests_total) if tests_total > 0 else 0.0
            else:
                if tests_total > 0 and node.status in {
                    NodeStatus.SPEC_AUDITED,
                    NodeStatus.SPEC_FROZEN,
                    NodeStatus.PROVED,
                    NodeStatus.VERIFIED,
                }:
                    pub_passed = len(node.sanity_checks)
                    non_degen = sum(
                        1
                        for c in (*node.sanity_checks, *node.catalog.non_degenerate_examples)
                        if detect_degenerate_example(c) is None
                    )
                    pub_weight = 1.0 if non_degen > 0 else 0.65
                    # Unexecuted held-back tests count as 0 passed until Referee runs them
                    test_ratio = (pub_passed * pub_weight) / tests_total
                elif node.status in {NodeStatus.PROVED, NodeStatus.VERIFIED}:
                    test_ratio = 0.40
                else:
                    test_ratio = 0.0

            # 2. Planted-error catch ratio (35%) — conservative baseline when uncalibrated
            planted_total = int(m.get("planted_total", len(node.catalog.incorrect_variants)))
            if planted_total > 0 and "planted_caught" in m:
                planted_ratio = int(m["planted_caught"]) / planted_total
            elif planted_total == 0:
                planted_ratio = (
                    0.50
                    if node.status
                    in {
                        NodeStatus.SPEC_AUDITED,
                        NodeStatus.SPEC_FROZEN,
                        NodeStatus.PROVED,
                        NodeStatus.VERIFIED,
                    }
                    else 0.0
                )
            else:
                planted_ratio = 0.0

            # 3. Independent semantic readback agreement (25%)
            if "readback_agreement" in m:
                readback_ratio = max(0.0, min(1.0, float(m["readback_agreement"])))
            elif node.catalog.readback_english.strip():
                readback_ratio = 1.0
            else:
                readback_ratio = (
                    0.50
                    if node.status
                    in {
                        NodeStatus.SPEC_AUDITED,
                        NodeStatus.SPEC_FROZEN,
                        NodeStatus.PROVED,
                        NodeStatus.VERIFIED,
                    }
                    else 0.0
                )

            own_score = round(
                0.40 * test_ratio + 0.35 * planted_ratio + 0.25 * readback_ratio,
                4,
            )

        # Post-audit drift check (STANDARD.md Rule 4 — also catches cleared `lean_spec == ""`)
        cur_sha = spec_content_sha256(node.lean_spec) if has_spec else ""
        if node.spec_sha256_at_audit and node.spec_sha256_at_audit != cur_sha:
            drifted_nodes.add(nid)
            own_score = min(own_score, 0.25)

        own_scores[nid] = round(max(0.0, min(1.0, own_score)), 4)

    # Fixed-point propagation of `min` faithfulness cap and blocked-fault cone over ALL effective deps
    scores: dict[str, float] = dict(own_scores)
    blocked_cone: set[str] = set(directly_blocked) | set(drifted_nodes)
    for _ in range(len(dag.topological_order) + 1):
        changed = False
        for nid in dag.topological_order:
            deps = effective_deps.get(nid, [])
            if deps:
                new_score = min(scores[nid], *(scores[d] for d in deps if d in scores))
                if new_score < scores[nid]:
                    scores[nid] = round(new_score, 4)
                    changed = True
                if nid not in blocked_cone and any(d in blocked_cone for d in deps):
                    blocked_cone.add(nid)
                    changed = True
        if not changed:
            break

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION:
            continue
        node.faithfulness_score = scores[nid]
        is_blocked = nid in blocked_cone
        has_spec = bool(node.lean_spec.strip())
        if node.kind == NodeKind.DEFINITION:
            node.proof_credited = (
                not is_blocked
                and node.status
                in {
                    NodeStatus.SPEC_AUDITED,
                    NodeStatus.SPEC_FROZEN,
                    NodeStatus.PROVED,
                    NodeStatus.VERIFIED,
                }
                and node.faithfulness_score >= faithfulness_threshold
                and has_spec
            )
        else:
            node.proof_credited = (
                not node.is_conjecture
                and not is_blocked
                and node.status == NodeStatus.VERIFIED
                and node.faithfulness_score >= faithfulness_threshold
            )

    return scores
