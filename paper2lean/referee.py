"""Golden-Library Referee, Planted-Error Calibration, Blind Tribunal, and Decision Cards.

Implements the verification & governance mechanisms from
"Tools for building a golden library for all of mathematics" (Jordan & Anthropic, 2026):
  - `Referee`: evaluates public + held-back tests, runs planted-error mutation tests
    ("calibrating the laser beam"), checks degenerate examples, and exposes ONLY a
    one-word verdict (`"PASS"` | `"FAIL"`) to the Author.
  - `Tribunal`: resolves disputes on frozen/depended-on definitions or statements via:
      (1) Automatic ruling when backed by a compiled Lean refutation proof, or
      (2) Blind 3-judge semantic panel (randomized A/B order, 2-of-3 majority; judges
          never see which version is incumbent, who raised the flag, or dependent proofs).
  - `DecisionCard`: structured 4-option (+ "Don't know / don't care") decision log with
    recommended choice and dual human/autonomous resolution.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
from typing import Callable

from .catalog import detect_degenerate_example
from .config import PipelineConfig
from .formalizer import _lake_cmd, _resolve_mathlib_imports
from .lean_syntax import is_valid_lean_ident, strip_lean_comments
from .models import (
    DecisionCard,
    FaultRecord,
    FaultSeverity,
    PaperDAG,
    PaperNode,
    PipelineMode,
)
from .verifier import _check_lake_dir_safe, _maybe_sandbox_cmd, audit_lean_source_text

DONT_KNOW_OPTION = "Don't know / don't care"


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
    degenerate_warnings: list[str] = field(default_factory=list)
    readback_agreement: float = 1.0
    work_orders: list[str] = field(default_factory=list)

    @property
    def author_verdict(self) -> str:
        """One-word verdict exposed to the Author (`PASS` or `FAIL`) to prevent test gaming."""
        tests_ok = self.tests_passed == self.tests_total
        held_ok = self.held_back_passed == self.held_back_total
        planted_ok = self.planted_caught == self.planted_total
        readback_ok = self.readback_agreement >= 0.66
        return "PASS" if (tests_ok and held_ok and planted_ok and readback_ok) else "FAIL"

    def to_metrics_dict(self) -> dict[str, object]:
        return {
            "tests_total": self.tests_total + self.held_back_total,
            "tests_passed": self.tests_passed + self.held_back_passed,
            "planted_total": self.planted_total,
            "planted_caught": self.planted_caught,
            "readback_agreement": self.readback_agreement,
        }


def _compile_lean_probe(
    project_dir: Path,
    config: PipelineConfig,
    source_code: str,
    timeout_s: int = 60,
) -> tuple[bool, str]:
    """Compile an isolated Lean probe inside `.lake/p2l_probes` with static audit + optional bwrap."""
    project_dir = project_dir.resolve()
    viols = audit_lean_source_text(source_code, "referee-probe.lean")
    if viols:
        return False, "Static audit rejected probe: " + "; ".join(viols)
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        return False, "Unsafe `.lake` dir: " + "; ".join(lake_viols)
    has_bwrap = shutil.which("bwrap") is not None
    if config.require_sandbox and not has_bwrap:
        return False, "require_sandbox=true but `bwrap` is unavailable."

    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=probe_dir, prefix="_p2l_ref_", delete=False, encoding="utf-8"
    ) as tf:
        tf.write(source_code)
        tmp_path = Path(tf.name)
    try:
        eff_timeout = max(timeout_s, 120) if config.use_mathlib else timeout_s
        cmd = _maybe_sandbox_cmd(
            _lake_cmd(config, "lean", str(tmp_path.relative_to(project_dir))),
            project_dir,
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        proc = subprocess.run(
            cmd,
            cwd=project_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=eff_timeout,
            check=False,
        )
        diag = (proc.stderr + "\n" + proc.stdout).strip()
        return proc.returncode == 0, diag
    except (subprocess.TimeoutExpired, OSError) as exc:
        return False, f"Probe execution failed: {exc}"
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


class Referee:
    """Independent Referee verifying held-back tests, planted errors, and non-degeneracy."""

    def __init__(
        self,
        compiler: Callable[[Path, PipelineConfig, str], tuple[bool, str]] | None = None,
    ) -> None:
        self._compiler = compiler or _compile_lean_probe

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
        imports = [f"import {m}" for m in _resolve_mathlib_imports(dag, config)]
        prelude_lines = [
            *imports,
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            *(prior_defs or []),
        ]

        # 1. Degenerate example audit
        for check in (*node.sanity_checks, *node.catalog.non_degenerate_examples):
            degen = detect_degenerate_example(check)
            if degen:
                report.degenerate_warnings.append(
                    f"Witness `{check[:60]}` flagged as degenerate ({degen})."
                )

        # 2. Public test facts
        pub_tests = list(dict.fromkeys([*node.sanity_checks, *node.catalog.test_facts]))
        report.tests_total = len(pub_tests)
        for test_code in pub_tests:
            src = "\n".join([*prelude_lines, "", node.lean_spec, "", test_code, ""])
            ok, _ = self._compiler(project_dir, config, src)
            if ok:
                report.tests_passed += 1
            else:
                report.work_orders.append(
                    f"Author repair order on `{node.id}`: public test failed."
                )

        # 3. Held-back tests (withheld from Author)
        held_tests = list(node.catalog.held_back_tests)
        report.held_back_total = len(held_tests)
        for test_code in held_tests:
            src = "\n".join([*prelude_lines, "", node.lean_spec, "", test_code, ""])
            ok, _ = self._compiler(project_dir, config, src)
            if ok:
                report.held_back_passed += 1
            else:
                report.work_orders.append(
                    f"Author repair order on `{node.id}`: held-back check failed (verdict withheld)."
                )

        # 4. Planted-error calibration ("laser beam"): each incorrect variant MUST fail >= 1 test
        all_tests = [*pub_tests, *held_tests]
        variants = list(node.catalog.incorrect_variants)
        report.planted_total = len(variants)
        for idx, bad_variant in enumerate(variants):
            if not all_tests:
                report.planted_missed_indices.append(idx)
                report.work_orders.append(
                    f"Cataloger/Referee work order on `{node.id}`: planted error #{idx + 1} "
                    "cannot be tested because 0 tests exist."
                )
                continue
            caught = False
            for test_code in all_tests:
                src = "\n".join([*prelude_lines, "", bad_variant, "", test_code, ""])
                ok, _ = self._compiler(project_dir, config, src)
                if not ok:
                    caught = True
                    break
            if caught:
                report.planted_caught += 1
            else:
                report.planted_missed_indices.append(idx)
                report.work_orders.append(
                    f"Cataloger/Referee work order on `{node.id}`: planted error #{idx + 1} "
                    "survived all tests — strengthen test_facts/held_back_tests."
                )

        # 5. Semantic readback agreement
        if readback_checker is not None:
            agrees = bool(readback_checker(node, node.catalog.readback_english))
            report.readback_agreement = 1.0 if agrees else 0.0
        elif node.catalog.readback_english.strip():
            report.readback_agreement = 1.0
        else:
            report.readback_agreement = 0.75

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


class Tribunal:
    """Adjudicates proposed changes to frozen definitions or statements with downstream dependents.

    - Track 1 (compiled refutation): if a Lean refutation proof compiles, rules `REPLACE`
      automatically with zero semantic debate.
    - Track 2 (blind 3-judge panel): shuffles incumbent and candidate into unlabeled Option A /
      Option B (hiding which is incumbent, who raised the flag, and dependent proofs).
      Three independent judges vote; 2-of-3 majority decides.
    """

    def __init__(
        self,
        compiler: Callable[[Path, PipelineConfig, str], tuple[bool, str]] | None = None,
    ) -> None:
        self._compiler = compiler or _compile_lean_probe

    def adjudicate_compiled_refutation(
        self,
        node: PaperNode,
        refutation_lean_code: str,
        project_dir: Path,
        config: PipelineConfig,
    ) -> TribunalRuling:
        """Track 1: verify a compiled refutation proof; valid refutation rules `REPLACE` automatically."""
        ok, diag = self._compiler(project_dir, config, refutation_lean_code)
        if ok:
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
                rationale="Automatic ruling: Lean kernel compiled the refutation proof.",
                fault_record=fault,
            )
        return TribunalRuling(
            node_id=node.id,
            track="compiled_refutation",
            decision="KEEP_INCUMBENT",
            votes_for_replacement=0,
            votes_for_incumbent=3,
            rationale=f"Submitted refutation failed to compile: {diag[:240]}",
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
            raise ValueError(f"Tribunal semantic panel requires exactly 3 independent judges, got {len(judges)}.")

        rng = random.Random(
            seed
            if seed is not None
            else int(hashlib.sha256(f"{node.id}:{incumbent_spec}:{candidate_spec}".encode("utf-8")).hexdigest()[:8], 16)
        )
        incumbent_is_a = bool(rng.randint(0, 1))
        option_a = incumbent_spec if incumbent_is_a else candidate_spec
        option_b = candidate_spec if incumbent_is_a else incumbent_spec

        votes_replace = 0
        votes_keep = 0
        for judge_fn in judges:
            # Judges receive ONLY (source_passage, option_a, option_b) — never incumbent/reporter/dependents
            raw_vote = (judge_fn(source_passage, option_a, option_b) or "").strip().upper()
            chose_a = raw_vote.startswith("A")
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
        return TribunalRuling(
            node_id=node.id,
            track="blind_semantic_panel",
            decision="REPLACE" if replace else "KEEP_INCUMBENT",
            votes_for_replacement=votes_replace,
            votes_for_incumbent=votes_keep,
            rationale=f"Blind 3-judge semantic panel voted {votes_replace} for replacement, {votes_keep} for incumbent.",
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
    if not options:
        raise ValueError("DecisionCard requires at least 1 option.")
    cleaned = [o.strip() for o in options[:4] if o.strip()]
    if DONT_KNOW_OPTION not in cleaned:
        cleaned.append(DONT_KNOW_OPTION)
    if not (0 <= recommended_index < len(cleaned) - 1):
        recommended_index = 0
    return DecisionCard(
        id=card_id,
        node_id=node_id,
        question=question.strip(),
        context=context.strip(),
        options=cleaned,
        recommended_index=recommended_index,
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
        # If human picks "Don't know / don't care", fall back to the recommended option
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
