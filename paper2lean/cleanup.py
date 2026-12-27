"""Golden-Library Cleanup Agents: The Balloonist & The Bridger.

Implements the two library-scale cleanup roles from
"Tools for building a golden library for all of mathematics" (Jordan & Anthropic, 2026):
  - Balloonist (`scan_ballooning`): detects oversized proofs and ad-hoc inline
    `def`/`structure`/`lemma`/`theorem` declarations that ballooned inside `Proofs/`
    and emits structured recataloging work orders (`audit/ballooning-scan.csv`).
  - Bridger (`scan_overlapping_definitions`): detects overlapping definitions across
    `Specs/Defs.lean` and retrieved library hits so every notion enters the library once
    or gets an explicit `comparison_owed` bridge-equivalence theorem work order.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
import re

from .formalizer import is_reparse_or_escape
from .lean_syntax import extract_declared_name, split_declaration_head, strip_lean_comments
from .models import FaultRecord, FaultSeverity, NodeKind, PaperDAG
from .retrieval import _score_overlap, _tokenize

_INLINE_DEF_RE = re.compile(
    r"(?:^|\n)\s*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(?:def|abbrev|structure|inductive|class)\s+([^\W\d][\w']*)"
)
_INLINE_AUX_LEMMA_RE = re.compile(
    r"(?:^|\n)\s*(?:(?:private|protected|local|scoped)\s+)*"
    r"(?:lemma|theorem)\s+([^\W\d][\w']*)"
)


@dataclass
class BallooningFinding:
    node_id: str
    lean_name: str
    proof_lines: int
    inline_defs: list[str]
    inline_lemmas: list[str]
    flagged: bool
    recommendation: str

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass
class BridgeWorkOrder:
    node_id: str
    lean_name: str
    overlaps_with: str
    overlap_kind: str  # "internal_definition" | "library_hit"
    similarity: float
    recommendation: str

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def scan_ballooning(
    dag: PaperDAG,
    project_dir: Path | None = None,
    max_proof_lines: int = 40,
) -> list[BallooningFinding]:
    """The Balloonist: scan proved declarations (and `Proofs/Solution.lean`) for ad-hoc bloat."""
    findings: list[BallooningFinding] = []
    expected_names: set[str] = set()

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}:
            continue
        if node.lean_name:
            expected_names.add(node.lean_name)
        cleaned = strip_lean_comments(node.lean_proof or "").strip()
        if not cleaned:
            continue
        head = strip_lean_comments(split_declaration_head(cleaned)).strip()
        body = cleaned[len(head) :] if head and cleaned.startswith(head) else cleaned
        body = re.sub(r"^\s*:=\s*(?:by\b)?", "", body, count=1).strip()
        body_lines = [ln for ln in body.splitlines() if ln.strip()]
        proof_loc = max(node.proof_lines_after_min, len(body_lines))

        inline_defs = [m.group(1) for m in _INLINE_DEF_RE.finditer(cleaned)]
        inline_lemmas = [
            m.group(1)
            for m in _INLINE_AUX_LEMMA_RE.finditer(cleaned)
            if m.group(1) != node.lean_name
        ]
        flagged = bool(inline_defs or inline_lemmas or proof_loc > max_proof_lines)
        if flagged:
            reasons: list[str] = []
            if proof_loc > max_proof_lines:
                reasons.append(f"proof spans {proof_loc} lines (> {max_proof_lines})")
            if inline_defs:
                reasons.append(f"defines inline object(s) {inline_defs}")
            if inline_lemmas:
                reasons.append(f"introduces uncataloged helper lemma(s) {inline_lemmas}")
            rec = "Recatalog into standalone library declarations: " + "; ".join(reasons) + "."
        else:
            rec = "Within library conciseness budget."

        findings.append(
            BallooningFinding(
                node_id=nid,
                lean_name=node.lean_name or nid,
                proof_lines=proof_loc,
                inline_defs=inline_defs,
                inline_lemmas=inline_lemmas,
                flagged=flagged,
                recommendation=rec,
            )
        )

    # Also scan `Proofs/Solution.lean` on disk for any uncataloged top-level defs/lemmas
    if project_dir is not None:
        proofs_dir = project_dir / "Proofs"
        sol_path = proofs_dir / "Solution.lean"
        if (
            not is_reparse_or_escape(proofs_dir, project_dir)
            and not is_reparse_or_escape(sol_path, proofs_dir)
            and sol_path.is_file()
        ):
            sol_clean = strip_lean_comments(sol_path.read_text(encoding="utf-8", errors="replace"))
            extra_defs = [m.group(1) for m in _INLINE_DEF_RE.finditer(sol_clean)]
            extra_lemmas = [
                m.group(1)
                for m in _INLINE_AUX_LEMMA_RE.finditer(sol_clean)
                if m.group(1) not in expected_names
            ]
            if extra_defs or extra_lemmas:
                findings.append(
                    BallooningFinding(
                        node_id="<Proofs/Solution.lean>",
                        lean_name="Proofs.Solution",
                        proof_lines=len([l for l in sol_clean.splitlines() if l.strip()]),
                        inline_defs=extra_defs,
                        inline_lemmas=extra_lemmas,
                        flagged=True,
                        recommendation=(
                            "Uncataloged top-level declarations found in Proofs/Solution.lean; "
                            "promote definitions to Specs/Defs.lean and catalog helper lemmas."
                        ),
                    )
                )

    return findings


def scan_overlapping_definitions(
    dag: PaperDAG,
    similarity_threshold: float = 0.72,
    record_faults: bool = False,
) -> list[BridgeWorkOrder]:
    """The Bridger: detect overlapping definitions across `Specs/Defs.lean` & library groundings."""
    orders: list[BridgeWorkOrder] = []
    def_nodes = [
        dag.nodes[nid]
        for nid in dag.topological_order
        if dag.nodes[nid].kind == NodeKind.DEFINITION and dag.nodes[nid].lean_spec.strip()
    ]

    # 1. Pairwise check among custom definitions in the paper
    sig_tokens: dict[str, set[str]] = {}
    for n in def_nodes:
        blob = f"{n.title} {n.lean_name} {strip_lean_comments(n.lean_spec)}"
        sig_tokens[n.id] = _tokenize(blob)

    seen_pairs: set[tuple[str, str]] = set()
    for i, n1 in enumerate(def_nodes):
        for n2 in def_nodes[i + 1 :]:
            score = _score_overlap(sig_tokens[n1.id], sig_tokens[n2.id])
            if score >= similarity_threshold:
                pair = (n1.id, n2.id)
                if pair not in seen_pairs:
                    seen_pairs.add(pair)
                    orders.append(
                        BridgeWorkOrder(
                            node_id=n2.id,
                            lean_name=n2.lean_name or n2.id,
                            overlaps_with=n1.lean_name or n1.id,
                            overlap_kind="internal_definition",
                            similarity=score,
                            recommendation=(
                                f"Unify `{n2.lean_name or n2.id}` with `{n1.lean_name or n1.id}` "
                                "or prove a bridge equivalence theorem connecting both formulations."
                            ),
                        )
                    )

    # 2. Check custom definitions against clean Mathlib / secondary library concept groundings
    for n in def_nodes:
        for hit in n.concept_groundings:
            if not hit.axioms_clean or hit.score < similarity_threshold:
                continue
            # If the custom definition already directly invokes the library declaration, no bridge needed
            if re.search(rf"\b{re.escape(hit.declaration_name.split('.')[-1])}\b", n.lean_spec):
                continue
            orders.append(
                BridgeWorkOrder(
                    node_id=n.id,
                    lean_name=n.lean_name or n.id,
                    overlaps_with=f"{hit.library}:{hit.declaration_name}",
                    overlap_kind="library_hit",
                    similarity=hit.score,
                    recommendation=(
                        f"Custom definition `{n.lean_name or n.id}` overlaps `{hit.library}:{hit.declaration_name}`; "
                        "either reuse the library definition directly or prove a bridge equivalence theorem (`comparison_owed`)."
                    ),
                )
            )

    if record_faults:
        existing_keys = {(f.node_id, f.code, f.source_ref) for f in dag.known_faults}
        for order in orders:
            key = (order.node_id, "COMPARISON_OWED", order.overlaps_with)
            if key not in existing_keys:
                existing_keys.add(key)
                dag.known_faults.append(
                    FaultRecord(
                        node_id=order.node_id,
                        severity=FaultSeverity.COMPARISON_OWED,
                        code="COMPARISON_OWED",
                        message=order.recommendation,
                        source_ref=order.overlaps_with,
                        repaired=False,
                    )
                )

    return orders
