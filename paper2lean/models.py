"""Typed domain models for the Paper-to-Lean-4 formalization pipeline."""

from __future__ import annotations

from dataclasses import asdict, dataclass, field, fields
from enum import Enum
from typing import Any


class PipelineMode(str, Enum):
    INTERACTIVE = "interactive"
    AUTONOMOUS = "autonomous"


class NodeKind(str, Enum):
    ASSUMPTION = "assumption"
    DEFINITION = "definition"
    PREREQUISITE = "prerequisite"
    LEMMA = "lemma"
    PROPOSITION = "proposition"
    THEOREM = "theorem"
    COROLLARY = "corollary"


class NodeStatus(str, Enum):
    PENDING = "pending"
    GROUNDED = "grounded"
    SPEC_AUDITED = "spec_audited"
    SPEC_FROZEN = "spec_frozen"
    PROVED = "proved"
    VERIFIED = "verified"
    ESCALATED = "escalated"
    FAILED = "failed"


class FaultSeverity(str, Enum):
    """Severity taxonomy modeled on `STANDARD.md` (Golden Library standard)."""

    CRITICAL = "critical"
    MAJOR = "major"
    COMPARISON_OWED = "comparison_owed"
    MINOR = "minor"


@dataclass
class CatalogEntry:
    """Independent catalog dossier collected before/alongside Lean formalization."""

    clauses: list[str] = field(default_factory=list)
    conventions: list[str] = field(default_factory=list)
    test_facts: list[str] = field(default_factory=list)
    held_back_tests: list[str] = field(default_factory=list)
    non_degenerate_examples: list[str] = field(default_factory=list)
    incorrect_variants: list[str] = field(default_factory=list)
    hypothesis_necessity_tests: list[str] = field(default_factory=list)
    readback_english: str = ""
    openly_stated_differences: list[str] = field(default_factory=list)
    source_citation: str = ""
    first_proved_by: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any] | None) -> "CatalogEntry":
        if not isinstance(data, dict):
            return cls()
        known = {f.name for f in fields(cls)}
        return cls(**{k: v for k, v in data.items() if k in known})


@dataclass
class DecisionCard:
    """Structured ruling card (4 options + 'Don't know / don't care', recommended option, audit trail)."""

    id: str
    node_id: str
    question: str
    context: str
    options: list[str]
    recommended_index: int = 0
    chosen_index: int | None = None
    decided_by: str = "pending"  # "pending" | "human" | "agent_autonomous" | "tribunal"
    rationale: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "DecisionCard":
        known = {f.name for f in fields(cls)}
        return cls(**{k: v for k, v in data.items() if k in known})


@dataclass
class FaultRecord:
    """Audited fault entry tracked in `audit/known-faults.csv`."""

    node_id: str
    severity: FaultSeverity
    code: str
    message: str
    source_ref: str = ""
    repaired: bool = False
    declaration_sha256: str = ""

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["severity"] = self.severity.value
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "FaultRecord":
        known = {f.name for f in fields(cls)}
        d = {k: v for k, v in data.items() if k in known}
        d["severity"] = FaultSeverity(d.get("severity", FaultSeverity.MINOR.value))
        return cls(**d)


@dataclass
class LibraryHit:
    library: str
    declaration_name: str
    signature: str
    source_ref: str
    score: float = 1.0
    axioms_clean: bool = True
    library_root: str = ""
    module_name: str = ""

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "LibraryHit":
        known = {f.name for f in fields(cls)}
        return cls(**{k: v for k, v in data.items() if k in known})


@dataclass
class AuditFinding:
    severity: str  # "error" | "warning" | "info"
    code: str
    node_id: str
    message: str
    suggestion: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "AuditFinding":
        known = {f.name for f in fields(cls)}
        return cls(**{k: v for k, v in data.items() if k in known})


@dataclass
class PaperNode:
    id: str
    kind: NodeKind
    title: str
    latex_body: str
    latex_proof: str = ""
    dependencies: list[str] = field(default_factory=list)
    cited_prerequisites: list[str] = field(default_factory=list)
    lean_name: str = ""
    lean_spec: str = ""
    lean_proof: str = ""
    sanity_checks: list[str] = field(default_factory=list)
    library_hits: list[LibraryHit] = field(default_factory=list)
    imported_from: list[LibraryHit] = field(default_factory=list)
    concept_groundings: list[LibraryHit] = field(default_factory=list)
    status: NodeStatus = NodeStatus.PENDING
    proved_by_tier: str = ""
    escalation_reason: str = ""
    proof_lines_before_min: int = 0
    proof_lines_after_min: int = 0
    minimization_note: str = ""
    is_conjecture: bool = False
    catalog: CatalogEntry = field(default_factory=CatalogEntry)
    faithfulness_score: float = 0.0
    proof_credited: bool = False
    spec_sha256_at_audit: str = ""

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["kind"] = self.kind.value
        data["status"] = self.status.value
        return data

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "PaperNode":
        known = {f.name for f in fields(cls)}
        d = {k: v for k, v in data.items() if k in known}
        d["kind"] = NodeKind(d["kind"])
        d["status"] = NodeStatus(d["status"])
        d["library_hits"] = [LibraryHit.from_dict(h) for h in d.get("library_hits", [])]
        d["concept_groundings"] = [LibraryHit.from_dict(h) for h in d.get("concept_groundings", [])]
        d["catalog"] = CatalogEntry.from_dict(d.get("catalog"))
        raw_imp = d.get("imported_from")
        if isinstance(raw_imp, list):
            d["imported_from"] = [LibraryHit.from_dict(h) for h in raw_imp]
        elif isinstance(raw_imp, dict):
            d["imported_from"] = [LibraryHit.from_dict(raw_imp)]
        else:
            d["imported_from"] = []
        return cls(**d)


@dataclass
class PaperDAG:
    title: str
    source_path: str
    standing_assumptions: list[str] = field(default_factory=list)
    nodes: dict[str, PaperNode] = field(default_factory=dict)
    topological_order: list[str] = field(default_factory=list)
    audit_log: list[str] = field(default_factory=list)
    prerequisites_resolved: bool = False
    semantic_findings: list[AuditFinding] = field(default_factory=list)
    decision_cards: list[DecisionCard] = field(default_factory=list)
    known_faults: list[FaultRecord] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "title": self.title,
            "source_path": self.source_path,
            "standing_assumptions": self.standing_assumptions,
            "nodes": {k: v.to_dict() for k, v in self.nodes.items()},
            "topological_order": self.topological_order,
            "audit_log": self.audit_log,
            "prerequisites_resolved": self.prerequisites_resolved,
            "semantic_findings": [f.to_dict() for f in self.semantic_findings],
            "decision_cards": [c.to_dict() for c in self.decision_cards],
            "known_faults": [f.to_dict() for f in self.known_faults],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "PaperDAG":
        return cls(
            title=data["title"],
            source_path=data["source_path"],
            standing_assumptions=list(data.get("standing_assumptions", [])),
            nodes={k: PaperNode.from_dict(v) for k, v in data.get("nodes", {}).items()},
            topological_order=list(data.get("topological_order", [])),
            audit_log=list(data.get("audit_log", [])),
            prerequisites_resolved=bool(data.get("prerequisites_resolved", False)),
            semantic_findings=[
                AuditFinding.from_dict(f) for f in data.get("semantic_findings", [])
            ],
            decision_cards=[
                DecisionCard.from_dict(c) for c in data.get("decision_cards", [])
            ],
            known_faults=[
                FaultRecord.from_dict(f) for f in data.get("known_faults", [])
            ],
        )


@dataclass
class VerificationReport:
    accepted: bool
    sandboxed: bool
    build_ok: bool
    comparator_ok: bool
    check_ok: bool
    static_audit_ok: bool
    axioms_used: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    raw_comparator_json: dict[str, Any] = field(default_factory=dict)
    raw_check_json: dict[str, Any] = field(default_factory=dict)
    kernel_verdicts: dict[str, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)
