"""Golden-Library Referee, Planted-Error Calibration, Blind Tribunal, and Decision Cards.

Implements the verification & governance mechanisms from
"Tools for building a golden library for all of mathematics" (Jordan & Anthropic, 2026):
  - `Referee`: audits definitions/specs and tests separately, evaluates public + held-back
    tests with `#print axioms` verification, runs planted-error mutation tests ("calibrating
    the laser beam") distinguishing compiler type rejections from infrastructure errors, and
    exposes ONLY a one-word verdict (`"PASS"` | `"FAIL"`) to the Author.
  - `Tribunal`: resolves disputes on frozen/depended-on definitions or statements via:
      (1) Track 1 (compiled refutation): Tribunal-controlled Lean harness importing only
          `Specs.Defs`, requiring a named `_p2l_refutation` declaration matching an explicit
          refutation type with zero `sorryAx`/disallowed axioms.
      (2) Track 2 (blind 3-judge semantic panel): shuffles incumbent and candidate into
          unlabeled Option A / Option B; strict vote parsing; 2-of-3 majority decides.
  - `DecisionCard`: structured 4-option (+ "Don't know / don't care") decision log with
    recommended choice and dual human/autonomous resolution.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
import random
import re
import tempfile
from typing import Callable, Literal

from .catalog import detect_degenerate_example
from .config import PipelineConfig
from .formalizer import (
    _collect_local_lake_packages,
    _named_sanity_declaration,
    _resolve_mathlib_imports,
)
from .lean_syntax import (
    count_top_level_declarations,
    extract_declared_name,
    normalize_guillemets,
    skip_lean_literal_or_ident,
    split_declaration_head,
    strip_lean_comments,
)
from .models import (
    DecisionCard,
    FaultRecord,
    FaultSeverity,
    NodeKind,
    PaperDAG,
    PaperNode,
    PipelineMode,
)
from .verifier import (
    _lake_cmd,
    _maybe_sandbox_cmd,
    _resolve_bwrap_binary,
    _run_subprocess,
    _validate_workspace_lake_config,
    audit_lean_source_text,
    extract_frozen_require_import_prefixes,
)

DONT_KNOW_OPTION = "Don't know / don't care"
_STRICT_VOTE_RE = re.compile(r"^(?:OPTION\s+)?([AB])(?:\s*[:.)].*)?$", re.IGNORECASE)
_BANNED_PROBE_SCOPE_RE = re.compile(
    r"(?:(?<!\.)\b(?:import|namespace|with_weak_namespace|set_option|section|end|open|variable|"
    r"universes?|attribute|notation|notation3|infix|infixl|infixr|prefix|postfix|export|trace_state|"
    r"dbg_trace|trace|run_elab|run_meta)\b|#[A-Za-z_]\w*)"
)


@dataclass(frozen=True)
class ProbeResult:
    """Three-state result distinguishing compilation success, Lean rejection, and infra/audit errors."""

    status: Literal["compiled", "type_error", "infra_error"]
    stdout: str = ""
    stderr: str = ""
    diag: str = ""


@dataclass
class RefereeReport:
    """Detailed internal Referee dossier (Author only ever receives `author_verdict`)."""

    node_id: str
    tests_total: int = 0
    tests_passed: int = 0
    held_back_total: int = 0
    held_back_passed: int = 0
    planted_total: int = 0
    planted_caught: int = 0
    planted_missed_indices: list[int] = field(default_factory=list)
    infra_errors: int = 0
    degenerate_warnings: list[str] = field(default_factory=list)
    non_degenerate_witness_count: int = 0
    readback_agreement: float = 0.0
    work_orders: list[str] = field(default_factory=list)

    @property
    def author_verdict(self) -> str:
        """One-word verdict exposed to the Author (`PASS` or `FAIL`) to prevent test gaming."""
        total_tests = self.tests_total + self.held_back_total
        has_tests = total_tests > 0
        tests_ok = self.tests_passed == self.tests_total
        held_ok = self.held_back_passed == self.held_back_total
        planted_ok = self.planted_caught == self.planted_total
        no_infra = self.infra_errors == 0
        non_degen_ok = self.non_degenerate_witness_count > 0
        readback_ok = self.readback_agreement >= 0.66
        return (
            "PASS"
            if (has_tests and tests_ok and held_ok and planted_ok and no_infra and non_degen_ok and readback_ok)
            else "FAIL"
        )

    def to_metrics_dict(self) -> dict[str, object]:
        return {
            "tests_total": self.tests_total + self.held_back_total,
            "tests_passed": self.tests_passed + self.held_back_passed,
            "planted_total": self.planted_total,
            "planted_caught": self.planted_caught,
            "readback_agreement": self.readback_agreement,
        }


def _check_axioms_stdout(
    stdout: str,
    decl_name: str,
    permitted_axioms: list[str],
    allow_sorry_ax: bool = False,
) -> tuple[bool, str]:
    """Verify line-anchored `#print axioms _root_.<decl_name>` output uses only permitted axioms."""
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if not lines:
        return False, f"Missing `#print axioms` output for `{decl_name}`."
    name_pat = rf"(?:_root_\.)?{re.escape(decl_name)}"
    dep_re = re.compile(rf"^['`\"]?{name_pat}['`\"]?\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
    no_re = re.compile(rf"^['`\"]?{name_pat}['`\"]?\s+does not depend on any axioms\s*$")
    permitted = set(permitted_axioms)
    if allow_sorry_ax:
        permitted.add("sorryAx")
    matched = False
    for ln in lines:
        m = dep_re.match(ln)
        if m:
            matched = True
            used = [a.strip() for a in m.group(1).split(",") if a.strip()]
            bad = [a for a in used if a not in permitted]
            if bad:
                return False, f"Forbidden axiom(s) used by `{decl_name}`: {bad}"
        elif no_re.match(ln):
            matched = True
    last = lines[-1]
    if not matched or not (dep_re.match(last) or no_re.match(last)):
        return False, f"Final stdout line did not confirm clean axioms for `{decl_name}`."
    return True, "Axioms clean."


def _run_lean_probe_raw(
    project_dir: Path,
    config: PipelineConfig,
    source_code: str,
    timeout_s: int = 60,
    expected_axiom_decl: str | None = None,
    allow_sorry_ax: bool = False,
) -> ProbeResult:
    """Execute an already-audited Lean probe inside `.lake/p2l_probes` with full process-tree cleanup."""
    project_dir = project_dir.resolve()
    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return ProbeResult("infra_error", diag="Unsafe workspace Lake config: " + "; ".join(cfg_errs[:3]))
    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return ProbeResult("infra_error", diag="require_sandbox=true but Linux `bwrap` is unavailable.")

    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=probe_dir, prefix="_p2l_ref_", delete=False, encoding="utf-8"
    ) as tf:
        tf.write(source_code)
        tmp_path = Path(tf.name)
    try:
        from .verifier import _workspace_declares_mathlib_transitively

        uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        eff_timeout = max(timeout_s, 120) if uses_mathlib else timeout_s
        try:
            base_cmd = _lake_cmd(config, "lean", str(tmp_path.relative_to(project_dir)), forbidden_root=project_dir)
        except FileNotFoundError as exc:
            return ProbeResult("infra_error", diag=str(exc))
        cmd = _maybe_sandbox_cmd(
            base_cmd,
            project_dir,
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        rc, out, err = _run_subprocess(cmd, project_dir, timeout=eff_timeout)
        diag = (err + "\n" + out).strip()
        if rc == 124 or rc == 127:
            return ProbeResult("infra_error", stdout=out, stderr=err, diag=diag)
        if rc != 0:
            return ProbeResult("type_error", stdout=out, stderr=err, diag=diag)
        if expected_axiom_decl:
            ax_ok, ax_msg = _check_axioms_stdout(
                out, expected_axiom_decl, config.permitted_axioms, allow_sorry_ax=allow_sorry_ax
            )
            if not ax_ok:
                # Axiom-check failure is NOT a type rejection (must never credit `planted_caught`)
                return ProbeResult("infra_error", stdout=out, stderr=err, diag=ax_msg)
        return ProbeResult("compiled", stdout=out, stderr=err, diag=diag)
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


def _audit_spec_piece(spec_code: str, is_definition: bool, label: str) -> list[str]:
    """Audit a definition or theorem spec with the exact Stage-4 exemption policy + scope/single-decl hygiene."""
    exempt = {"FORBIDDEN_INSTANCE"} if is_definition else {"FORBIDDEN_SORRY"}
    viols = audit_lean_source_text(spec_code, label, exempt_codes=exempt)
    if not is_definition:
        viols.extend(audit_lean_source_text(split_declaration_head(spec_code), f"{label}-head"))
    cleaned = normalize_guillemets(strip_lean_comments(spec_code))
    if _BANNED_PROBE_SCOPE_RE.search(cleaned):
        viols.append(f"Spec `{label}` contains forbidden scope/`#`-command/set_option/trace token.")
    decl_count = count_top_level_declarations(spec_code)
    if decl_count != 1:
        viols.append(f"Spec `{label}` must contain exactly 1 top-level declaration (found {decl_count}).")
    return viols


def _audit_test_piece(
    test_code: str,
    label: str,
    extra_allowed_imports: tuple[str, ...] = (),
) -> list[str]:
    """Audit a public/held-back test with ZERO exemptions (no `sorry`, no meta-exec, no imports)."""
    cleaned = normalize_guillemets(strip_lean_comments(test_code))
    viols = audit_lean_source_text(
        test_code,
        label,
        enforce_import_allowlist=True,
        extra_allowed_imports=extra_allowed_imports,
    )
    if _BANNED_PROBE_SCOPE_RE.search(cleaned):
        viols.append(f"Test `{label}` contains forbidden scope/`#`-command/trace token.")
    return viols


def _coerce_probe_result(raw: ProbeResult | tuple[bool, str]) -> ProbeResult:
    """Support both 3-state `ProbeResult` compilers and legacy `(ok, diag)` test stubs."""
    if isinstance(raw, ProbeResult):
        return raw
    ok, diag = raw
    return ProbeResult("compiled" if ok else "type_error", diag=diag)


class Referee:
    """Independent Referee verifying held-back tests, planted errors, and non-degeneracy."""

    def __init__(
        self,
        compiler: Callable[[Path, PipelineConfig, str], ProbeResult | tuple[bool, str]] | None = None,
    ) -> None:
        self._compiler = compiler

    def _exec_probe(
        self,
        project_dir: Path,
        config: PipelineConfig,
        source_code: str,
        expected_axiom_decl: str | None = None,
        allow_sorry_ax: bool = False,
    ) -> ProbeResult:
        if self._compiler is not None:
            return _coerce_probe_result(self._compiler(project_dir, config, source_code))
        return _run_lean_probe_raw(
            project_dir,
            config,
            source_code,
            expected_axiom_decl=expected_axiom_decl,
            allow_sorry_ax=allow_sorry_ax,
        )

    def evaluate_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        config: PipelineConfig,
        prior_defs: list[str] | None = None,
        readback_checker: Callable[[PaperNode, str], bool] | None = None,
    ) -> RefereeReport:
        """Evaluate public tests, held-back tests, planted incorrect variants, and readback."""
        report = RefereeReport(node_id=node.id)
        project_dir = project_dir.resolve()
        is_def = node.kind == NodeKind.DEFINITION
        extra_allowed = tuple(
            dict.fromkeys(
                [
                    *config.allowed_import_prefixes,
                    *extract_frozen_require_import_prefixes(project_dir),
                ]
            )
        )

        # Build imports: prefer workspace `Specs.Defs` only when evaluating a non-def with no custom prior_defs
        imports: list[str] = [f"import {m}" for m in _resolve_mathlib_imports(dag, config)]
        _, local_dep_imports = _collect_local_lake_packages(dag)
        for mod in local_dep_imports:
            imports.append(f"import {mod}")
        if not is_def and prior_defs is None and (project_dir / "Specs" / "Defs.lean").is_file():
            imports = ["import Specs.Defs"]

        # Audit prior_defs & target spec BEFORE running any Lean subprocess.
        # When evaluating a dependent DEFINITION with `prior_defs=None`, auto-collect preceding
        # DEFINITION specs from `dag.topological_order` (since `Specs.Defs` is omitted to avoid collision).
        if prior_defs is not None:
            audited_prior_defs = list(prior_defs)
        elif is_def:
            audited_prior_defs = []
            for pid in dag.topological_order:
                if pid == node.id:
                    break
                pnode = dag.nodes.get(pid)
                if pnode is not None and pnode.kind == NodeKind.DEFINITION and pnode.lean_spec.strip():
                    audited_prior_defs.append(pnode.lean_spec.strip())
        else:
            audited_prior_defs = []
        for idx, pdef in enumerate(audited_prior_defs):
            p_viols = audit_lean_source_text(
                pdef, f"referee-prior-{idx}", exempt_codes={"FORBIDDEN_INSTANCE"}
            )
            if p_viols:
                report.infra_errors += 1
                report.work_orders.append(
                    f"Auditor error on `{node.id}`: prior definition failed static audit: {p_viols[0]}"
                )
                return report

        spec_viols = _audit_spec_piece(node.lean_spec, is_def, f"referee-spec:{node.id}")
        if spec_viols:
            report.infra_errors += 1
            report.work_orders.append(
                f"Author repair order on `{node.id}`: spec failed static audit: {spec_viols[0]}"
            )
            return report

        prelude_lines = [
            *imports,
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            *audited_prior_defs,
        ]

        # 1. Prepare and strictly audit tests (reject empty / comment-only / declaration-free tests)
        #    and track non-degenerate status ONLY across compiled, passing tests!
        def _prepare_test(test_code: str, tag: str) -> tuple[str | None, str | None, str]:
            t_viols = _audit_test_piece(test_code, tag, extra_allowed_imports=extra_allowed)
            if t_viols:
                return None, None, t_viols[0]
            decl_count = count_top_level_declarations(test_code)
            if decl_count != 1:
                return None, None, f"Test `{tag}` must contain exactly 1 top-level Lean declaration (found {decl_count})."
            rewritten, new_idx = _named_sanity_declaration(test_code, 0)
            ax_decl = f"_p2l_sanity_{new_idx}" if new_idx > 0 else extract_declared_name(rewritten)
            if not ax_decl:
                return None, None, f"Test `{tag}` does not declare a verifiable Lean theorem/example."
            rewritten = f"{rewritten}\n#print axioms _root_.{ax_decl}"
            return rewritten, ax_decl, ""

        # For theorem/lemma specs (`:= by sorry`), tests invoking the theorem transitively depend on
        # `sorryAx` (the test code itself is statically audited with zero `sorry` allowed).
        allow_spec_sorry_ax = not is_def

        # 2. Public test facts
        pub_tests = list(dict.fromkeys([*node.sanity_checks, *node.catalog.test_facts]))
        report.tests_total = len(pub_tests)
        prepared_all_tests: list[tuple[str, str | None]] = []
        for idx, test_code in enumerate(pub_tests):
            degen = detect_degenerate_example(test_code)
            if degen:
                report.degenerate_warnings.append(
                    f"Public test #{idx + 1} (`{test_code[:50]}`) flagged as degenerate ({degen})."
                )
            rewritten, ax_decl, err_msg = _prepare_test(test_code, f"pub-test:{node.id}:{idx}")
            if rewritten is None:
                report.infra_errors += 1
                report.work_orders.append(
                    f"Cataloger repair order on `{node.id}`: public test #{idx + 1} failed static audit: {err_msg}"
                )
                continue
            prepared_all_tests.append((rewritten, ax_decl))
            src = "\n".join([*prelude_lines, "", node.lean_spec, "", rewritten, ""])
            res = self._exec_probe(
                project_dir, config, src, expected_axiom_decl=ax_decl, allow_sorry_ax=allow_spec_sorry_ax
            )
            if res.status == "compiled":
                report.tests_passed += 1
                if degen is None:
                    report.non_degenerate_witness_count += 1
            elif res.status == "infra_error":
                report.infra_errors += 1
                report.work_orders.append(
                    f"Infrastructure error checking public test #{idx + 1} on `{node.id}`: {res.diag[:200]}"
                )
            else:
                report.work_orders.append(
                    f"Author repair order on `{node.id}`: public test #{idx + 1} failed."
                )

        # 3. Held-back tests (withheld from Author)
        held_tests = list(node.catalog.held_back_tests)
        report.held_back_total = len(held_tests)
        for idx, test_code in enumerate(held_tests):
            degen = detect_degenerate_example(test_code)
            if degen:
                report.degenerate_warnings.append(
                    f"Held-back test #{idx + 1} (`{test_code[:50]}`) flagged as degenerate ({degen})."
                )
            rewritten, ax_decl, err_msg = _prepare_test(test_code, f"held-test:{node.id}:{idx}")
            if rewritten is None:
                report.infra_errors += 1
                report.work_orders.append(
                    f"Cataloger repair order on `{node.id}`: held-back test #{idx + 1} failed static audit: {err_msg}"
                )
                continue
            prepared_all_tests.append((rewritten, ax_decl))
            src = "\n".join([*prelude_lines, "", node.lean_spec, "", rewritten, ""])
            res = self._exec_probe(
                project_dir, config, src, expected_axiom_decl=ax_decl, allow_sorry_ax=allow_spec_sorry_ax
            )
            if res.status == "compiled":
                report.held_back_passed += 1
                if degen is None:
                    report.non_degenerate_witness_count += 1
            elif res.status == "infra_error":
                report.infra_errors += 1
                report.work_orders.append(
                    f"Infrastructure error checking held-back test #{idx + 1} on `{node.id}`: {res.diag[:200]}"
                )
            else:
                report.work_orders.append(
                    f"Author repair order on `{node.id}`: held-back check failed (verdict withheld)."
                )

        # 4. Planted-error calibration ("laser beam"): each incorrect variant MUST fail with `type_error`
        #    (NEVER credit `infra_error` or axiom-audit failures as caught!)
        variants = list(node.catalog.incorrect_variants)
        report.planted_total = len(variants)
        for idx, bad_variant in enumerate(variants):
            if not prepared_all_tests:
                report.planted_missed_indices.append(idx)
                report.work_orders.append(
                    f"Cataloger/Referee work order on `{node.id}`: planted error #{idx + 1} "
                    "cannot be tested because 0 valid tests exist."
                )
                continue
            bad_viols = _audit_spec_piece(bad_variant, is_def, f"planted-variant:{node.id}:{idx}")
            if bad_viols:
                report.infra_errors += 1
                report.planted_missed_indices.append(idx)
                report.work_orders.append(
                    f"Referee work order on `{node.id}`: planted error #{idx + 1} failed static audit "
                    f"(not a valid Lean calibration probe): {bad_viols[0]}"
                )
                continue
            bad_decl_name = extract_declared_name(bad_variant)
            if node.lean_name and bad_decl_name != node.lean_name:
                report.infra_errors += 1
                report.planted_missed_indices.append(idx)
                report.work_orders.append(
                    f"Referee work order on `{node.id}`: planted error #{idx + 1} declared "
                    f"`{bad_decl_name}` instead of `{node.lean_name}` (would cause false-positive name mismatch)."
                )
                continue
            caught = False
            saw_infra = False
            for rewritten, ax_decl in prepared_all_tests:
                src = "\n".join([*prelude_lines, "", bad_variant, "", rewritten, ""])
                res = self._exec_probe(
                    project_dir, config, src, expected_axiom_decl=ax_decl, allow_sorry_ax=allow_spec_sorry_ax
                )
                if res.status == "type_error":
                    caught = True
                    break
                if res.status == "infra_error":
                    saw_infra = True
            if caught:
                report.planted_caught += 1
            else:
                report.planted_missed_indices.append(idx)
                if saw_infra:
                    report.infra_errors += 1
                    report.work_orders.append(
                        f"Infrastructure error during planted-error calibration #{idx + 1} on `{node.id}`."
                    )
                else:
                    report.work_orders.append(
                        f"Cataloger/Referee work order on `{node.id}`: planted error #{idx + 1} "
                        "survived all tests — strengthen test_facts/held_back_tests."
                    )

        # 5. Semantic readback agreement (fail-closed when readback is missing!)
        if readback_checker is not None:
            agrees = bool(readback_checker(node, node.catalog.readback_english))
            report.readback_agreement = 1.0 if agrees else 0.0
        elif node.catalog.readback_english.strip():
            report.readback_agreement = 1.0
        else:
            report.readback_agreement = 0.0
            report.work_orders.append(
                f"Referee work order on `{node.id}`: missing Lean-to-English readback (`readback_english`)."
            )

        return report


@dataclass
class TribunalRuling:
    """Outcome of a Tribunal proceeding on a frozen definition or statement."""

    node_id: str
    track: str  # "compiled_refutation" | "blind_semantic_panel"
    decision: str  # "REPLACE" | "KEEP_INCUMBENT"
    votes_for_replacement: int
    votes_for_incumbent: int
    rationale: str
    fault_record: FaultRecord | None = None


def _expected_refutation_head(node: PaperNode) -> str | None:
    """Build the exact refutation header `theorem _p2l_refutation[.{u,...}] : ¬ (<prop>)`."""
    if node.kind == NodeKind.DEFINITION or not node.lean_spec.strip():
        return None
    head = strip_lean_comments(split_declaration_head(node.lean_spec)).strip()
    m = re.match(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
        r"(?:theorem|lemma)\s+(?:«[^»]+»|[^\W\d][\w']*(?:\.[^\W\d][\w']*)*)\s*(?P<univ>\.\{[^}]*\})?\s*(?P<rest>.*)$",
        head,
        re.DOTALL,
    )
    if not m:
        return None
    univ = (m.group("univ") or "").strip()
    rest = m.group("rest").strip()
    if rest.startswith(":"):
        return f"theorem _p2l_refutation{univ} : ¬ ({rest[1:].strip()})"
    depth = 0
    colon_idx = -1
    i = 0
    n_rest = len(rest)
    while i < n_rest:
        nxt_i = skip_lean_literal_or_ident(rest, i)
        if nxt_i is not None and nxt_i > i:
            i = nxt_i
            continue
        ch = rest[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = rest[i + 1] if i + 1 < n_rest else ""
            prev = rest[i - 1] if i > 0 else ""
            if nxt != "=" and prev != ":":
                colon_idx = i
                break
        i += 1
    if colon_idx == -1:
        return None
    binders = rest[:colon_idx].strip()
    ret_ty = rest[colon_idx + 1 :].strip()
    prop = f"¬ (∀ {binders}, {ret_ty})" if binders else f"¬ ({ret_ty})"
    return f"theorem _p2l_refutation{univ} : {prop}"


class Tribunal:
    """Adjudicates proposed changes to frozen definitions or statements with downstream dependents.

    - Track 1 (compiled refutation): wraps the submission in a Tribunal-controlled harness
      importing ONLY `Specs.Defs`, requires a single clean `theorem _p2l_refutation : <expected>`
      declaration with zero `sorryAx`/disallowed axioms, and rules `REPLACE` only on valid proof.
    - Track 2 (blind 3-judge panel): shuffles incumbent and candidate into unlabeled Option A /
      Option B (hiding which is incumbent, who raised the flag, and dependent proofs).
      Strict vote parsing (`A`/`B`/`Option A`/`Option B`); 2-of-3 explicit votes required to replace.
    """

    def __init__(
        self,
        compiler: Callable[[Path, PipelineConfig, str], ProbeResult | tuple[bool, str]] | None = None,
    ) -> None:
        self._compiler = compiler

    def adjudicate_compiled_refutation(
        self,
        node: PaperNode,
        refutation_lean_code: str,
        project_dir: Path,
        config: PipelineConfig,
        expected_refutation_type: str | None = None,
    ) -> TribunalRuling:
        """Track 1: verify a strict `_p2l_refutation` proof in a Tribunal-controlled harness."""
        project_dir = project_dir.resolve()
        code = (refutation_lean_code or "").strip()
        if not code:
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="KEEP_INCUMBENT",
                votes_for_replacement=0,
                votes_for_incumbent=3,
                rationale="Rejected empty refutation submission.",
            )

        if expected_refutation_type and expected_refutation_type.strip():
            exp_head = re.sub(r"\s+", " ", f"theorem _p2l_refutation : {expected_refutation_type.strip()}").strip()
        else:
            raw_exp = _expected_refutation_head(node)
            exp_head = re.sub(r"\s+", " ", raw_exp).strip() if raw_exp else ""
        if not exp_head:
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="KEEP_INCUMBENT",
                votes_for_replacement=0,
                votes_for_incumbent=3,
                rationale=(
                    "Refutation of a definition requires an explicit `expected_refutation_type` "
                    "(e.g., a counterexample proposition contradicting a required property)."
                ),
            )

        extra_allowed = tuple(
            dict.fromkeys(
                [
                    *config.allowed_import_prefixes,
                    *extract_frozen_require_import_prefixes(project_dir),
                ]
            )
        )
        viols = _audit_test_piece(code, f"tribunal-refut:{node.id}", extra_allowed_imports=extra_allowed)
        if viols:
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="KEEP_INCUMBENT",
                votes_for_replacement=0,
                votes_for_incumbent=3,
                rationale=f"Refutation rejected by static audit: {'; '.join(viols[:3])}",
            )

        if count_top_level_declarations(code) != 1 or extract_declared_name(code) != "_p2l_refutation":
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="KEEP_INCUMBENT",
                votes_for_replacement=0,
                votes_for_incumbent=3,
                rationale="Refutation must contain exactly 1 declaration named `_p2l_refutation`.",
            )

        cand_head = re.sub(r"\s+", " ", strip_lean_comments(split_declaration_head(code))).strip()
        if cand_head != exp_head:
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="KEEP_INCUMBENT",
                votes_for_replacement=0,
                votes_for_incumbent=3,
                rationale=f"Refutation type mismatch. Expected `{exp_head}`, got `{cand_head}`.",
            )

        # Tribunal-controlled harness: import Specs.Defs (never Specs.Challenge!), forbid autoImplicit, print axioms
        harness_imports = ["import Specs.Defs"] if (project_dir / "Specs" / "Defs.lean").is_file() else []
        harness = "\n".join(
            [
                *harness_imports,
                "set_option autoImplicit false",
                "set_option relaxedAutoImplicit false",
                "",
                code,
                "#print axioms _root_._p2l_refutation",
                "",
            ]
        )

        if self._compiler is not None:
            res = _coerce_probe_result(self._compiler(project_dir, config, harness))
        else:
            res = _run_lean_probe_raw(
                project_dir, config, harness, expected_axiom_decl="_p2l_refutation"
            )

        if res.status == "compiled":
            fault = FaultRecord(
                node_id=node.id,
                severity=FaultSeverity.CRITICAL,
                code="TRIBUNAL_COMPILED_REFUTATION",
                message="Compiled Lean refutation proved current frozen statement/definition faulty.",
                source_ref=node.catalog.source_citation,
                repaired=False,
            )
            return TribunalRuling(
                node_id=node.id,
                track="compiled_refutation",
                decision="REPLACE",
                votes_for_replacement=3,
                votes_for_incumbent=0,
                rationale="Automatic ruling: Lean kernel compiled `_p2l_refutation` with clean axioms.",
                fault_record=fault,
            )
        return TribunalRuling(
            node_id=node.id,
            track="compiled_refutation",
            decision="KEEP_INCUMBENT",
            votes_for_replacement=0,
            votes_for_incumbent=3,
            rationale=f"Submitted refutation failed verification ({res.status}): {res.diag[:240]}",
        )

    def adjudicate_semantic_panel(
        self,
        node: PaperNode,
        source_passage: str,
        incumbent_spec: str,
        candidate_spec: str,
        judges: list[Callable[[str, str, str], str]],
        seed: int | None = None,
    ) -> TribunalRuling:
        """Track 2: blind 3-judge clause-by-clause vote (`'A'` or `'B'`) in randomized order."""
        if len(judges) != 3:
            raise ValueError(
                f"Tribunal semantic panel requires exactly 3 independent judges, got {len(judges)}."
            )

        rng = random.Random(
            seed
            if seed is not None
            else int(
                hashlib.sha256(f"{node.id}:{incumbent_spec}:{candidate_spec}".encode("utf-8")).hexdigest()[:8],
                16,
            )
        )
        incumbent_is_a = bool(rng.randint(0, 1))
        option_a = incumbent_spec if incumbent_is_a else candidate_spec
        option_b = candidate_spec if incumbent_is_a else incumbent_spec

        votes_replace = 0
        votes_keep = 0
        abstentions = 0
        for judge_fn in judges:
            # Judges receive ONLY (source_passage, option_a, option_b) — never incumbent/reporter/dependents
            raw_vote = (judge_fn(source_passage, option_a, option_b) or "").strip()
            m = _STRICT_VOTE_RE.fullmatch(raw_vote)
            if not m:
                abstentions += 1
                continue
            chose_a = m.group(1).upper() == "A"
            if (chose_a and incumbent_is_a) or ((not chose_a) and (not incumbent_is_a)):
                votes_keep += 1
            else:
                votes_replace += 1

        replace = votes_replace >= 2
        fault = (
            FaultRecord(
                node_id=node.id,
                severity=FaultSeverity.MAJOR,
                code="TRIBUNAL_SEMANTIC_REPLACEMENT",
                message=f"Blind 3-judge Tribunal voted {votes_replace}-to-{votes_keep} to replace frozen spec.",
                source_ref=node.catalog.source_citation,
                repaired=False,
            )
            if replace
            else None
        )
        abstain_note = f", {abstentions} abstention(s)" if abstentions else ""
        return TribunalRuling(
            node_id=node.id,
            track="blind_semantic_panel",
            decision="REPLACE" if replace else "KEEP_INCUMBENT",
            votes_for_replacement=votes_replace,
            votes_for_incumbent=votes_keep,
            rationale=(
                f"Blind 3-judge semantic panel voted {votes_replace} for replacement, "
                f"{votes_keep} for incumbent{abstain_note}."
            ),
            fault_record=fault,
        )


def create_decision_card(
    card_id: str,
    node_id: str,
    question: str,
    context: str,
    options: list[str],
    recommended_index: int = 0,
) -> DecisionCard:
    """Create a 4-option (+ 'Don't know / don't care') Decision Card per Jordan & Anthropic."""
    orig_rec = (
        options[recommended_index].strip()
        if 0 <= recommended_index < len(options) and isinstance(options[recommended_index], str)
        else ""
    )
    cleaned = [
        o.strip()
        for o in options
        if isinstance(o, str) and o.strip() and o.strip().lower() != DONT_KNOW_OPTION.lower()
    ][:4]
    if not cleaned:
        raise ValueError("DecisionCard requires at least 1 substantive non-empty option.")
    if orig_rec in cleaned:
        rec_idx = cleaned.index(orig_rec)
    elif 0 <= recommended_index < len(cleaned):
        rec_idx = recommended_index
    else:
        rec_idx = 0
    cleaned.append(DONT_KNOW_OPTION)
    return DecisionCard(
        id=card_id,
        node_id=node_id,
        question=question.strip(),
        context=context.strip(),
        options=cleaned,
        recommended_index=rec_idx,
    )


def resolve_decision_card(
    card: DecisionCard,
    mode: PipelineMode,
    human_callback: Callable[[DecisionCard], tuple[int, str]] | None = None,
    autonomous_selector: Callable[[DecisionCard], tuple[int, str]] | None = None,
) -> DecisionCard:
    """Resolve a DecisionCard via human ruling (interactive) or self-ruling (autonomous)."""
    if mode == PipelineMode.INTERACTIVE and human_callback is not None:
        idx, rationale = human_callback(card)
        if not (0 <= idx < len(card.options)):
            idx = card.recommended_index
        if card.options[idx] == DONT_KNOW_OPTION:
            idx = card.recommended_index
            rationale = (rationale + " (deferred to recommended option)").strip()
        card.chosen_index = idx
        card.decided_by = "human"
        card.rationale = rationale
        return card

    if autonomous_selector is not None:
        idx, rationale = autonomous_selector(card)
        if not (0 <= idx < len(card.options)) or card.options[idx] == DONT_KNOW_OPTION:
            idx = card.recommended_index
        card.chosen_index = idx
        card.decided_by = "agent_autonomous"
        card.rationale = rationale
        return card

    card.chosen_index = card.recommended_index
    card.decided_by = "agent_autonomous"
    card.rationale = "Autonomous ruling adopted recommended option."
    return card
