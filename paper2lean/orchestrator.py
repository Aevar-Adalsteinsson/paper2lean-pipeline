"""End-to-end single-machine pipeline orchestrator (dual-mode interactive & autonomous)."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Callable

from .catalog import catalog_dag, compute_faithfulness_scores, spec_content_sha256
from .cleanup import BallooningFinding, BridgeWorkOrder, scan_ballooning, scan_overlapping_definitions
from .config import PipelineConfig
from .exporter import (
    export_audit_report,
    export_blueprint_markdown,
    export_companion_latex,
    export_golden_library_bundle,
)
from .formalizer import (
    FormalizerBackend,
    _sha256_file,
    autoformalize_dag,
    build_formalizer_backend,
    clear_specs_manifest,
    freeze_specs_manifest,
    is_reparse_or_escape,
    is_symlink_or_junction,
    materialize_external_dependencies,
    refactor_specs_dag,
    safe_write_text,
    scaffold_lean_workspace,
    verify_specs_manifest,
    verify_workspace_toolchain_file,
    write_solution_only,
)
from .ingest import ingest_latex
from .lean_syntax import extract_declared_name, is_valid_lean_ident, split_declaration_head
from .models import (
    AuditFinding,
    FaultRecord,
    FaultSeverity,
    NodeKind,
    NodeStatus,
    PaperDAG,
    PaperNode,
    VerificationReport,
)
from .prover import (
    ProverBackend,
    WorkspaceTamperError,
    _path_has_reparse_ancestor,
    _snapshot_lake_packages_digests,
    _snapshot_workspace_lean_files,
    prove_dag,
)
from .retrieval import ground_definitions, resolve_prerequisites
from .semantic_audit import run_semantic_gate
from .verifier import (
    _audit_entire_workspace,
    _check_lake_dir_safe,
    _validate_lake_manifest_json,
    _validate_lakefile_toml,
    _verify_lake_packages_on_disk,
    audit_lean_source_text,
    extract_frozen_require_import_prefixes,
    verify_lean_project,
)


@dataclass
class PipelineRunResult:
    dag: PaperDAG
    project_dir: Path
    semantic_passed: bool
    semantic_findings: list[AuditFinding]
    prover_outcomes: dict[str, str]
    verification: VerificationReport | None
    blueprint_path: Path
    audit_report_path: Path
    companion_tex_path: Path | None = None


def _record_fault(
    dag: PaperDAG,
    node_id: str,
    severity: FaultSeverity,
    code: str,
    message: str,
) -> None:
    """Append a deduplicated standing fault to `dag.known_faults`."""
    for existing in dag.known_faults:
        if (
            not existing.repaired
            and existing.node_id == node_id
            and existing.code == code
            and existing.message == message
        ):
            return
    dag.known_faults.append(
        FaultRecord(
            node_id=node_id,
            severity=severity,
            code=code,
            message=message,
            repaired=False,
        )
    )


def _mark_faults_repaired(dag: PaperDAG, code_prefixes: tuple[str, ...]) -> None:
    """Mark previously logged pipeline faults as repaired once the corresponding stage passes."""
    for f in dag.known_faults:
        if not f.repaired and any(f.code.startswith(pref) for pref in code_prefixes):
            f.repaired = True


def save_state(dag: PaperDAG, state_path: Path) -> None:
    """Atomically persist pipeline state JSON, refusing symlink/junction targets."""
    state_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(dag.to_dict(), indent=2) + "\n"
    safe_write_text(state_path, payload, state_path.parent)


def load_state(state_path: Path) -> PaperDAG:
    return PaperDAG.from_dict(json.loads(state_path.read_text(encoding="utf-8")))


def apply_specs_from_json(dag: PaperDAG, specs_path: Path) -> None:
    """Validate all entries first, then apply pre-formalized Lean specs & sanity checks atomically."""
    raw = json.loads(specs_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(f"Specs JSON {specs_path} must be an object mapping node_id -> spec.")

    validated: list[tuple[str, str | None, list[str] | None, str | None, bool]] = []
    unknown_keys: list[str] = []
    for nid, entry in raw.items():
        if nid not in dag.nodes:
            unknown_keys.append(nid)
            continue
        if isinstance(entry, str):
            validated.append((nid, entry, [], None, True))
        elif isinstance(entry, dict):
            spec_val: str | None = None
            sc_val: list[str] | None = None
            proof_val: str | None = None
            if "lean_spec" in entry:
                if not isinstance(entry["lean_spec"], str):
                    raise ValueError(f"`lean_spec` for `{nid}` must be a string.")
                spec_val = entry["lean_spec"]
            if "sanity_checks" in entry:
                sc = entry["sanity_checks"]
                if not isinstance(sc, list) or not all(isinstance(x, str) for x in sc):
                    raise ValueError(f"`sanity_checks` for `{nid}` must be a list of strings.")
                sc_val = list(sc)
            if "lean_proof" in entry:
                if not isinstance(entry["lean_proof"], str):
                    raise ValueError(f"`lean_proof` for `{nid}` must be a string.")
                proof_val = entry["lean_proof"]
            validated.append((nid, spec_val, sc_val, proof_val, False))
        else:
            raise ValueError(f"Invalid spec entry for `{nid}` in {specs_path}")

    for nid in unknown_keys:
        dag.audit_log.append(f"Warning: spec JSON key `{nid}` does not match any DAG node.")
    for nid, spec_val, sc_val, proof_val, reset_sc in validated:
        node = dag.nodes[nid]
        old_spec = node.lean_spec
        if spec_val is not None:
            node.lean_spec = spec_val
        if reset_sc or sc_val is not None:
            node.sanity_checks = sc_val if sc_val is not None else []
        if proof_val is not None:
            node.lean_proof = proof_val
        elif node.lean_spec != old_spec:
            node.lean_proof = ""


def _sync_declared_lean_names(dag: PaperDAG) -> None:
    """Sync `node.lean_name` from `extract_declared_name(node.lean_spec)` when user specs choose
    custom Lean identifiers (so Stages 3, 4, 5, and 6 always agree on declaration names)."""
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION or not node.lean_spec.strip():
            continue
        declared = extract_declared_name(node.lean_spec)
        if declared and is_valid_lean_ident(declared):
            node.lean_name = declared


def run_pipeline(
    tex_path: Path,
    workspace_dir: Path,
    config: PipelineConfig,
    spec_provider: Callable[[PaperDAG], None] | None = None,
    specs_json_path: Path | None = None,
    approval_callback: Callable[[PaperDAG, list[AuditFinding]], bool] | None = None,
    escalation_callback: Callable[[PaperNode, str], str | None] | None = None,
    extra_library_indices: dict[str, Path] | None = None,
    prover_backend: ProverBackend | None = None,
    formalizer_backend: FormalizerBackend | None = None,
    resume: bool = False,
) -> PipelineRunResult:
    """Execute Stages 1–7 end-to-end with atomic resumable state persistence."""
    workspace_dir = workspace_dir.resolve()
    state_path = workspace_dir / "pipeline_state.json"
    if resume and not state_path.exists():
        raise FileNotFoundError(
            f"Cannot --resume: `{state_path}` does not exist in {workspace_dir}."
        )
    workspace_dir.mkdir(parents=True, exist_ok=True)

    dag: PaperDAG | None = None
    state_dirty = False
    tampered = False
    semantic_ok = False
    findings: list[AuditFinding] = []
    prover_outcomes: dict[str, str] = {}
    verification: VerificationReport | None = None
    frozen_digests: dict[str, str] | None = None

    try:
        # Stage 1 & 2: Resume existing state or ingest fresh paper & resolve prerequisites
        if resume:
            manifest_p = workspace_dir / ".specs_manifest.json"
            if is_reparse_or_escape(manifest_p, workspace_dir):
                raise RuntimeError("Refusing to resume: `.specs_manifest.json` must not be a symlink.")
            specs_already_frozen = manifest_p.exists()
            if specs_already_frozen and (specs_json_path is not None or spec_provider is not None):
                raise ValueError(
                    "Cannot supply new --specs or spec_provider with --resume on an already-frozen "
                    "workspace; run without --resume to re-scaffold and re-audit Specs/."
                )
            if specs_already_frozen:
                pre_resume_violations = verify_specs_manifest(workspace_dir)
                pre_resume_violations.extend(_validate_lakefile_toml(workspace_dir))
                resume_mf_errs = _validate_lake_manifest_json(workspace_dir)
                pre_resume_violations.extend(resume_mf_errs)
                if not resume_mf_errs:
                    pre_resume_violations.extend(_verify_lake_packages_on_disk(workspace_dir))
                if not pre_resume_violations:
                    extra_allowed = tuple(
                        dict.fromkeys(
                            [
                                *config.allowed_import_prefixes,
                                *extract_frozen_require_import_prefixes(workspace_dir),
                            ]
                        )
                    )
                    pre_resume_violations.extend(
                        _audit_entire_workspace(workspace_dir, extra_allowed_imports=extra_allowed)
                    )
                if pre_resume_violations:
                    raise RuntimeError(
                        "Refusing to resume on tampered frozen workspace: "
                        + "; ".join(pre_resume_violations)
                    )
            if is_reparse_or_escape(state_path, workspace_dir):
                raise RuntimeError("Refusing to resume: `pipeline_state.json` must not be a symlink.")
            tc_err = verify_workspace_toolchain_file(workspace_dir)
            if tc_err:
                raise RuntimeError(f"Refusing to resume: {tc_err}")
            dag = load_state(state_path)
            if specs_already_frozen:
                state_viols: list[str] = []
                extra_allowed_resume = tuple(
                    dict.fromkeys(
                        [
                            *config.allowed_import_prefixes,
                            *extract_frozen_require_import_prefixes(workspace_dir),
                        ]
                    )
                )
                # Pin `is_conjecture` against SHA-256-frozen `comparator.json["theorem_names"]` so
                # editing `pipeline_state.json` before `--resume` cannot skip required theorems!
                frozen_comp_p = workspace_dir / "comparator.json"
                frozen_theorem_names: set[str] | None = None
                if frozen_comp_p.is_file() and not is_reparse_or_escape(frozen_comp_p, workspace_dir):
                    try:
                        frozen_comp_obj = json.loads(frozen_comp_p.read_text(encoding="utf-8"))
                        if isinstance(frozen_comp_obj.get("theorem_names"), list):
                            frozen_theorem_names = set(frozen_comp_obj["theorem_names"])
                    except (OSError, json.JSONDecodeError):
                        state_viols.append("unreadable frozen comparator.json on --resume")
                if frozen_theorem_names is not None:
                    active_dag_theorems = {
                        dag.nodes[nid].lean_name
                        for nid in dag.topological_order
                        if dag.nodes[nid].kind not in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}
                        and not dag.nodes[nid].is_conjecture
                    }
                    missing_frozen = sorted(frozen_theorem_names - active_dag_theorems)
                    if missing_frozen:
                        state_viols.append(
                            f"frozen theorem(s) missing, renamed, or demoted in pipeline_state.json: {missing_frozen}"
                        )
                for nid in dag.topological_order:
                    node = dag.nodes[nid]
                    if node.kind == NodeKind.ASSUMPTION:
                        continue
                    if (
                        frozen_theorem_names is not None
                        and node.kind != NodeKind.DEFINITION
                        and node.lean_name in frozen_theorem_names
                        and node.is_conjecture
                    ):
                        state_viols.append(
                            f"tampered `is_conjecture=true` on frozen theorem `{nid}` (`{node.lean_name}`)"
                        )
                    if not is_valid_lean_ident(node.lean_name):
                        state_viols.append(f"invalid lean_name `{node.lean_name!r}` on node `{nid}`")
                    if node.lean_spec.strip():
                        exempt = (
                            {"FORBIDDEN_INSTANCE"}
                            if node.kind == NodeKind.DEFINITION
                            else {"FORBIDDEN_SORRY"}
                        )
                        state_viols.extend(
                            audit_lean_source_text(
                                node.lean_spec, f"state-spec:{nid}", exempt_codes=exempt
                            )
                        )
                        if node.kind != NodeKind.DEFINITION:
                            state_viols.extend(
                                audit_lean_source_text(
                                    split_declaration_head(node.lean_spec), f"state-head:{nid}"
                                )
                            )
                    if node.lean_proof.strip():
                        state_viols.extend(
                            audit_lean_source_text(
                                node.lean_proof,
                                f"state-proof:{nid}",
                                enforce_import_allowlist=True,
                                extra_allowed_imports=extra_allowed_resume,
                            )
                        )
                if state_viols:
                    raise RuntimeError(
                        "Refusing to resume: `pipeline_state.json` failed static security audit: "
                        + "; ".join(state_viols[:4])
                    )
            findings = list(dag.semantic_findings)
            state_dirty = True
            dag.audit_log.append(f"Resumed pipeline state from {state_path.name}.")
            if not dag.prerequisites_resolved and not specs_already_frozen:
                resolve_prerequisites(dag, config, extra_indices=extra_library_indices)
                ground_definitions(dag, config, extra_indices=extra_library_indices)
                save_state(dag, state_path)
        else:
            specs_already_frozen = False
            dag = ingest_latex(tex_path)
            # Clear any stale frozen manifest BEFORE overwriting pipeline_state.json
            clear_specs_manifest(workspace_dir)
            state_dirty = True
            save_state(dag, state_path)
            resolve_prerequisites(dag, config, extra_indices=extra_library_indices)
            ground_definitions(dag, config, extra_indices=extra_library_indices)
            catalog_dag(dag)
            save_state(dag, state_path)

        # Stage 3 & 4: Populate specs, refactor concisely, sync Lean names, scaffold, audit, freeze
        if specs_already_frozen:
            frozen_digests = json.loads(
                (workspace_dir / ".specs_manifest.json").read_text(encoding="utf-8")
            )
            semantic_ok = True
        else:
            if specs_json_path is not None:
                apply_specs_from_json(dag, specs_json_path)
            if spec_provider is not None:
                spec_provider(dag)
            autoformalize_dag(dag, config, backend=formalizer_backend)
            _sync_declared_lean_names(dag)
            scaffold_lean_workspace(workspace_dir, dag, config)
            # Materialize external Lake dependencies BEFORE Stage 3.5 equivalence probes ONLY when
            # `enable_spec_refactor` is active with an LLM refactoring backend.
            active_refactor_backend = (
                (
                    formalizer_backend
                    if formalizer_backend is not None
                    else build_formalizer_backend(config, for_refactor=True)
                )
                if config.enable_spec_refactor
                else None
            )
            if active_refactor_backend is not None:
                materialize_external_dependencies(workspace_dir, config)
            pre_refactor_ws = (
                _snapshot_workspace_lean_files(workspace_dir)
                if active_refactor_backend is not None
                else None
            )
            pre_refactor_pkg = (
                _snapshot_lake_packages_digests(workspace_dir)
                if active_refactor_backend is not None
                else None
            )
            lake_manifest_p = workspace_dir / "lake-manifest.json"
            pre_refactor_lake_manifest = (
                _sha256_file(lake_manifest_p)
                if active_refactor_backend is not None
                and lake_manifest_p.is_file()
                and not is_symlink_or_junction(lake_manifest_p)
                else None
            )
            refactored_actions = refactor_specs_dag(
                dag,
                config,
                project_dir=workspace_dir,
                backend=formalizer_backend,
            )
            if active_refactor_backend is not None:
                assert pre_refactor_ws is not None and pre_refactor_pkg is not None
                if pre_refactor_lake_manifest is not None:
                    if (
                        is_symlink_or_junction(lake_manifest_p)
                        or not lake_manifest_p.is_file()
                        or _sha256_file(lake_manifest_p) != pre_refactor_lake_manifest
                    ):
                        raise WorkspaceTamperError(
                            "Formalizer backend tampered with `lake-manifest.json` during Stage 3.5."
                        )
                lake_viols = _check_lake_dir_safe(workspace_dir)
                if lake_viols:
                    raise WorkspaceTamperError(
                        f"Formalizer backend compromised `.lake` during Stage 3.5: {'; '.join(lake_viols)}"
                    )
                if (workspace_dir / "lakefile.lean").exists() or is_symlink_or_junction(
                    workspace_dir / "lakefile.lean"
                ):
                    raise WorkspaceTamperError(
                        "Formalizer backend dropped rogue `lakefile.lean` during Stage 3.5."
                    )
                post_ws_lean, post_ws_links, post_proofs_hash = _snapshot_workspace_lean_files(
                    workspace_dir
                )
                if post_ws_links or post_ws_links != pre_refactor_ws[1]:
                    raise WorkspaceTamperError(
                        f"Formalizer backend planted symlink/junction(s) during Stage 3.5: {post_ws_links}"
                    )
                if pre_refactor_ws[2] is not None and post_proofs_hash != pre_refactor_ws[2]:
                    raise WorkspaceTamperError(
                        "Formalizer backend tampered with `Proofs.lean` during Stage 3.5."
                    )
                dropped_lean = sorted(set(post_ws_lean) - set(pre_refactor_ws[0]))
                if dropped_lean:
                    for rel in dropped_lean:
                        if not _path_has_reparse_ancestor(workspace_dir, rel):
                            try:
                                (workspace_dir / rel).unlink(missing_ok=True)
                            except OSError:
                                pass
                    raise WorkspaceTamperError(
                        f"Formalizer backend dropped unexpected Lean file(s) during Stage 3.5: {[str(p) for p in dropped_lean]}"
                    )
                modified_non_spec_lean = sorted(
                    rel
                    for rel, old_hash in pre_refactor_ws[0].items()
                    if rel.parts[0].lower() != "specs"
                    and rel.as_posix().lower() != "specs.lean"
                    and post_ws_lean.get(rel) != old_hash
                )
                if modified_non_spec_lean:
                    raise WorkspaceTamperError(
                        f"Formalizer backend modified or deleted existing non-Specs Lean file(s) during Stage 3.5: "
                        f"{[str(p) for p in modified_non_spec_lean]}"
                    )
                post_pkg_digests, post_pkg_links = _snapshot_lake_packages_digests(workspace_dir)
                if post_pkg_links or post_pkg_links != pre_refactor_pkg[1] or post_pkg_digests != pre_refactor_pkg[0]:
                    raise WorkspaceTamperError(
                        "Formalizer backend tampered with `.lake/packages/` during Stage 3.5."
                    )
            if refactored_actions or active_refactor_backend is not None:
                # Always regenerate disk Specs/ from the in-memory `dag` after any external refactor
                # backend ran so unaudited disk edits can never be frozen.
                _sync_declared_lean_names(dag)
                scaffold_lean_workspace(workspace_dir, dag, config)
            save_state(dag, state_path)

            semantic_ok, findings = run_semantic_gate(
                dag, config, approval_callback=approval_callback
            )
            dag.semantic_findings = list(findings)
            if semantic_ok:
                _mark_faults_repaired(dag, ("STAGE4_",))
                # Record post-audit spec digests (STANDARD.md Rule 4)
                for nid in dag.topological_order:
                    n = dag.nodes[nid]
                    if n.kind != NodeKind.ASSUMPTION and n.lean_spec.strip():
                        n.spec_sha256_at_audit = spec_content_sha256(n.lean_spec)
            else:
                for f in findings:
                    if f.severity == "error":
                        _record_fault(
                            dag,
                            f.node_id,
                            FaultSeverity.MAJOR,
                            f"STAGE4_{f.code}",
                            f.message,
                        )
            save_state(dag, state_path)
            if semantic_ok:
                # Materialize external Lake dependencies BEFORE freezing so `lake-manifest.json` is pinned
                materialize_external_dependencies(workspace_dir, config)
                _, frozen_digests = freeze_specs_manifest(workspace_dir)
                dag.audit_log.append("Froze Specs/ & config SHA-256 manifest (.specs_manifest.json).")
                save_state(dag, state_path)

        if semantic_ok:
            # Stage 5: Tiered proving (writes ONLY Proofs/Solution.lean; persists per-node progress)
            try:
                prover_outcomes = prove_dag(
                    dag,
                    workspace_dir,
                    config,
                    backend=prover_backend,
                    escalation_callback=escalation_callback,
                    expected_digests=frozen_digests,
                    on_node_updated=lambda cur_dag: save_state(cur_dag, state_path),
                )
            except RuntimeError as exc:
                if "Specs.Defs failed to build" in str(exc):
                    for nid in dag.topological_order:
                        if dag.nodes[nid].kind == NodeKind.DEFINITION:
                            dag.nodes[nid].status = NodeStatus.FAILED
                            dag.nodes[nid].escalation_reason = str(exc)[:300]
                    _record_fault(
                        dag,
                        "<Specs/Defs.lean>",
                        FaultSeverity.CRITICAL,
                        "STAGE5_SPECS_BUILD_FAILED",
                        str(exc)[:300],
                    )
                    save_state(dag, state_path)
                raise
            write_solution_only(workspace_dir, dag)
            save_state(dag, state_path)

            escalated_nodes = [
                nid
                for nid in dag.topological_order
                if dag.nodes[nid].kind not in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}
                and not dag.nodes[nid].is_conjecture
                and dag.nodes[nid].status == NodeStatus.ESCALATED
            ]
            required_theorems = [
                nid
                for nid in dag.topological_order
                if dag.nodes[nid].kind not in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}
                and not dag.nodes[nid].is_conjecture
            ]

            # Stage 6: Hardened Lean 4.35+ verification
            if not required_theorems:
                verification = VerificationReport(
                    accepted=False,
                    sandboxed=False,
                    build_ok=False,
                    comparator_ok=False,
                    check_ok=False,
                    static_audit_ok=True,
                    warnings=[
                        "Workspace contains only open conjectures/definitions (0 required theorems to prove)."
                    ],
                )
                dag.audit_log.append(
                    "Stage 6 skipped theorem verification: 0 non-conjecture theorems in workspace."
                )
            else:
                verification = verify_lean_project(
                    workspace_dir, config, expected_digests=frozen_digests
                )
                if verification.accepted:
                    _mark_faults_repaired(
                        dag, ("STAGE5_SPECS_BUILD_FAILED", "STAGE6_VERIFICATION_FAILED")
                    )
                    for nid in dag.topological_order:
                        node = dag.nodes[nid]
                        if node.kind == NodeKind.DEFINITION:
                            node.status = NodeStatus.VERIFIED
                            node.escalation_reason = ""
                        elif (
                            node.kind != NodeKind.ASSUMPTION
                            and not node.is_conjecture
                        ):
                            node.status = NodeStatus.VERIFIED
                            node.escalation_reason = ""
                        elif node.is_conjecture:
                            node.status = NodeStatus.SPEC_FROZEN
                    dag.audit_log.append("Stage 6 hardened verification ACCEPTED.")
                elif escalated_nodes:
                    for esc_nid in escalated_nodes:
                        _record_fault(
                            dag,
                            esc_nid,
                            FaultSeverity.MAJOR,
                            "STAGE6_VERIFICATION_FAILED",
                            f"Verification blocked by escalated node `{esc_nid}`.",
                        )
                    dag.audit_log.append(
                        f"Stage 6 verification rejected due to {len(escalated_nodes)} "
                        f"escalated node(s): {escalated_nodes}. Completed proofs preserved for --resume."
                    )
                else:
                    specs_build_failed = not verification.build_ok and any(
                        "lake build (Specs)" in e or "Specs.Sanity" in e for e in verification.errors
                    )
                    for nid in dag.topological_order:
                        node = dag.nodes[nid]
                        if node.status == NodeStatus.PROVED:
                            node.status = NodeStatus.FAILED
                        elif specs_build_failed and node.kind == NodeKind.DEFINITION:
                            node.status = NodeStatus.FAILED
                            node.escalation_reason = (
                                "; ".join(verification.errors[:2])[:300]
                                if verification.errors
                                else "Specs build failed in Stage 6."
                            )
                    _record_fault(
                        dag,
                        "<Stage6>",
                        FaultSeverity.CRITICAL,
                        "STAGE6_VERIFICATION_FAILED",
                        "; ".join(verification.errors[:3])[:400] or "Stage 6 verification rejected.",
                    )
                    dag.audit_log.append(
                        f"Stage 6 hardened verification REJECTED: {'; '.join(verification.errors[:3])}"
                    )
            save_state(dag, state_path)
    except WorkspaceTamperError:
        tampered = True
        raise
    finally:
        # Stage 7: Export reports only when the run actually began modifying state and workspace is untampered
        blueprint_path = workspace_dir / "blueprint.md"
        audit_report_path = workspace_dir / "AUDIT_REPORT.md"
        companion_tex_path = workspace_dir / "proof_companion.tex"
        if dag is not None and state_dirty and not tampered:
            if not is_symlink_or_junction(workspace_dir):
                catalog_dag(dag)
                ballooning_findings: list[BallooningFinding] = scan_ballooning(dag, workspace_dir)
                bridge_orders: list[BridgeWorkOrder] = scan_overlapping_definitions(
                    dag, record_faults=True
                )
                compute_faithfulness_scores(
                    dag, faithfulness_threshold=config.faithfulness_threshold
                )
                save_state(dag, state_path)
                blueprint_path = export_blueprint_markdown(dag, blueprint_path)
                audit_report_path = export_audit_report(dag, findings, verification, audit_report_path)
                companion_tex_path = export_companion_latex(
                    dag, companion_tex_path, verification=verification
                )
                if config.export_golden_library_bundle:
                    export_golden_library_bundle(
                        dag,
                        workspace_dir,
                        config,
                        verification=verification,
                        ballooning=ballooning_findings,
                        bridge_orders=bridge_orders,
                    )

    return PipelineRunResult(
        dag=dag,
        project_dir=workspace_dir,
        semantic_passed=semantic_ok,
        semantic_findings=findings,
        prover_outcomes=prover_outcomes,
        verification=verification,
        blueprint_path=blueprint_path,
        audit_report_path=audit_report_path,
        companion_tex_path=companion_tex_path,
    )
