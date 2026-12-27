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

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)
