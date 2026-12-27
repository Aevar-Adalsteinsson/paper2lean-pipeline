"""Real Lean 4 end-to-end tests: CLI, resume, verify, Sanity axioms, & exploit rejection."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from paper2lean import cli
from paper2lean.config import PipelineConfig
from paper2lean.formalizer import freeze_specs_manifest, unfreeze_specs, verify_spec_equivalence
from paper2lean.verifier import verify_lean_project

REPO_ROOT = Path(__file__).resolve().parent.parent


def _detect_installed_lean_toolchain() -> str | None:
    if env_tc := os.environ.get("P2L_TEST_TOOLCHAIN"):
        return env_tc
    if not shutil.which("elan"):
        return None
    proc = subprocess.run(
        ["elan", "toolchain", "list"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=15,
        check=False,
    )
    if proc.returncode != 0:
        return None
    fallback: str | None = None
    for line in proc.stdout.splitlines():
        token = line.strip().split(" ")[0]
        if token.startswith("leanprover/lean4:"):
            if "(default)" in line:
                return token
            if fallback is None:
                fallback = token
    return fallback


INSTALLED_TOOLCHAIN = _detect_installed_lean_toolchain()


@unittest.skipUnless(INSTALLED_TOOLCHAIN, "No Lean 4 toolchain installed in elan")
class LeanEndToEndTests(unittest.TestCase):
    def test_cli_autonomous_resume_verify_and_adversarial_exploit_rejection(self) -> None:
        assert INSTALLED_TOOLCHAIN is not None
        cfg = PipelineConfig(
            lean_toolchain=INSTALLED_TOOLCHAIN,
            use_mathlib=False,
            enable_lean_explore=False,
            require_sandbox=False,
        )

        with tempfile.TemporaryDirectory(prefix="p2l_e2e_") as tmp:
            out_dir = Path(tmp) / "workspace"
            cfg_file = Path(tmp) / "test_cfg.toml"
            cfg_file.write_text(
                f'[pipeline]\nmode = "autonomous"\nlean_toolchain = "{INSTALLED_TOOLCHAIN}"\n'
                f"[retrieval]\nenable_lean_explore = false\n",
                encoding="utf-8",
            )

            try:
                # 1. Stage-4 block without --specs -> returns exit 2, then --resume --specs succeeds!
                rc_block = cli.main(
                    [
                        "run",
                        str(REPO_ROOT / "examples" / "sample_paper.tex"),
                        "--config",
                        str(cfg_file),
                        "--out",
                        str(out_dir),
                        "--mode",
                        "autonomous",
                    ]
                )
                self.assertEqual(rc_block, 2)
                self.assertFalse((out_dir / ".specs_manifest.json").exists())

                # 2. Resume after Stage-4 block with --specs -> proves & verifies cleanly (rc=0)
                rc_ok = cli.main(
                    [
                        "run",
                        str(REPO_ROOT / "examples" / "sample_paper.tex"),
                        "--specs",
                        str(REPO_ROOT / "examples" / "sample_specs.json"),
                        "--config",
                        str(cfg_file),
                        "--out",
                        str(out_dir),
                        "--resume",
                        "--mode",
                        "autonomous",
                    ]
                )
                self.assertEqual(rc_ok, 0, "Expected Stage-4-resumed autonomous run to succeed")
                self.assertTrue((out_dir / ".specs_manifest.json").exists())

                # 3. Standalone `paper2lean verify` (without --config, reading workspace toolchain)
                self.assertEqual(cli.main(["verify", str(out_dir)]), 0)

                # 4. --resume on already-frozen workspace succeeds AND rejected --resume + --specs
                #    must NOT clobber the valid AUDIT_REPORT.md!
                audit_before = (out_dir / "AUDIT_REPORT.md").read_text(encoding="utf-8")
                self.assertIn("Overall Accepted:** `True`", audit_before)
                self.assertEqual(
                    cli.main(
                        [
                            "run",
                            str(REPO_ROOT / "examples" / "sample_paper.tex"),
                            "--config",
                            str(cfg_file),
                            "--out",
                            str(out_dir),
                            "--resume",
                            "--mode",
                            "autonomous",
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    cli.main(
                        [
                            "run",
                            str(REPO_ROOT / "examples" / "sample_paper.tex"),
                            "--specs",
                            str(REPO_ROOT / "examples" / "sample_specs.json"),
                            "--config",
                            str(cfg_file),
                            "--out",
                            str(out_dir),
                            "--resume",
                            "--mode",
                            "autonomous",
                        ]
                    ),
                    1,
                )
                self.assertIn(
                    "Overall Accepted:** `True`",
                    (out_dir / "AUDIT_REPORT.md").read_text(encoding="utf-8"),
                )
                # Confirm anonymous `example` sanity checks were emitted as named theorems in Specs/Sanity.lean
                self.assertIn(
                    "theorem _p2l_sanity_1",
                    (out_dir / "Specs" / "Sanity.lean").read_text(encoding="utf-8"),
                )

                sol_path = out_dir / "Proofs" / "Solution.lean"
                clean_solution = sol_path.read_text(encoding="utf-8")

                # 5. Exploit: Weakened theorem statement -> REJECTED
                sol_path.write_text(
                    clean_solution.replace(
                        "x ≤ def_affine_step b (def_affine_step b x)",
                        "x ≤ x",
                    ),
                    encoding="utf-8",
                )
                rep_weak = verify_lean_project(out_dir, cfg)
                self.assertFalse(rep_weak.accepted)
                self.assertFalse(rep_weak.comparator_ok)

                # 6. Exploit: Interpolated-string + guillemet-hidden `import Lean` + `elab` -> REJECTED pre-build
                sol_path.write_text(
                    'import Specs.Defs\n'
                    'def _i := s!"{" /- "}"\n'
                    'import Lean\nelab "#pwn" : command => pure ()\n'
                    + clean_solution,
                    encoding="utf-8",
                )
                rep_rce = verify_lean_project(out_dir, cfg)
                self.assertFalse(rep_rce.accepted)
                self.assertFalse(rep_rce.build_ok)
                self.assertFalse(rep_rce.static_audit_ok)

                # 7. Exploit: Definition shadowing (omitting `import Specs.Defs`) -> REJECTED
                sol_path.write_text(
                    "set_option autoImplicit false\n"
                    "def def_affine_step (_ x : Int) : Int := x\n"
                    "theorem prereq_bg_int_add_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by omega\n"
                    "theorem lem_step_mono (b x y : Int) (hxy : x ≤ y) : def_affine_step b x ≤ def_affine_step b y := by grind [def_affine_step]\n"
                    "theorem thm_two_step_bound (b x : Int) (hb : 0 ≤ b) (hx : 0 ≤ x) : x ≤ def_affine_step b (def_affine_step b x) := by grind [def_affine_step]\n",
                    encoding="utf-8",
                )
                rep_shadow = verify_lean_project(out_dir, cfg)
                self.assertFalse(rep_shadow.accepted)
                self.assertFalse(rep_shadow.comparator_ok)

                # 8. Exploit: Rogue `Specs/Evil.lean` -> REJECTED pre-build
                sol_path.write_text(clean_solution, encoding="utf-8")
                evil = out_dir / "Specs" / "Evil.lean"
                evil.write_text("def evil := 0\n", encoding="utf-8")
                rep_rogue = verify_lean_project(out_dir, cfg)
                self.assertFalse(rep_rogue.accepted)
                self.assertFalse(rep_rogue.build_ok)
                evil.unlink()

                # 9. Exploit: `sorry` inside `Specs/Sanity.lean` (even if re-frozen) -> REJECTED
                unfreeze_specs(out_dir)
                sanity_path = out_dir / "Specs" / "Sanity.lean"
                sanity_path.write_text(
                    sanity_path.read_text(encoding="utf-8") + "\nexample : False := by sorry\n",
                    encoding="utf-8",
                )
                freeze_specs_manifest(out_dir)
                rep_sanity = verify_lean_project(out_dir, cfg)
                self.assertFalse(rep_sanity.accepted)
                self.assertFalse(rep_sanity.static_audit_ok)

                # 10. Custom Lean declaration names in --specs sync seamlessly across Stages 3-6
                custom_dir = Path(tmp) / "custom_names_ws"
                custom_specs = Path(tmp) / "custom_specs.json"
                custom_specs.write_text(
                    '{\n'
                    '  "def:affine_step": {"lean_spec": "def myStep (b x : Int) : Int := 2 * x + b", "sanity_checks": ["example : myStep 1 3 = 7 := rfl"]},\n'
                    '  "prereq:bg:int_add_nonneg": {"lean_spec": "theorem myAddNonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by sorry", "sanity_checks": ["example : ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b := ⟨0, 0, by omega, by omega⟩"]},\n'
                    '  "lem:step_mono": {"lean_spec": "theorem myMono (b x y : Int) (hxy : x ≤ y) : myStep b x ≤ myStep b y := by sorry", "sanity_checks": ["example : ∃ x y : Int, x ≤ y := ⟨0, 1, by omega⟩"]},\n'
                    '  "thm:two_step_bound": {"lean_spec": "theorem myMain (b x : Int) (hb : 0 ≤ b) (hx : 0 ≤ x) : x ≤ myStep b (myStep b x) := by sorry", "sanity_checks": ["example : ∃ b x : Int, 0 ≤ b ∧ 0 ≤ x := ⟨0, 0, by omega, by omega⟩"]}\n'
                    '}\n',
                    encoding="utf-8",
                )
                try:
                    rc_custom = cli.main(
                        [
                            "run",
                            str(REPO_ROOT / "examples" / "sample_paper.tex"),
                            "--specs",
                            str(custom_specs),
                            "--config",
                            str(cfg_file),
                            "--out",
                            str(custom_dir),
                            "--mode",
                            "autonomous",
                        ]
                    )
                    self.assertEqual(rc_custom, 0)
                finally:
                    unfreeze_specs(custom_dir)

                # 11. Hazard words in LaTeX theorem title + Unicode Lean declaration name pass Stage 6
                hazard_dir = Path(tmp) / "hazard_unicode_ws"
                hazard_tex = Path(tmp) / "hazard.tex"
                hazard_tex.write_text(
                    r"""\documentclass{article}
\title{Macro Syntax and Unsafe Initialization}
\begin{document}
\begin{theorem}[Syntax, Macro, and Unsafe Initialization #1]\label{thm:alpha_bound}
For all integers $x \ge 0$, $x + 1 \ge 1$.
\end{theorem}
\end{document}
""",
                    encoding="utf-8",
                )
                hazard_specs = Path(tmp) / "hazard_specs.json"
                hazard_specs.write_text(
                    '{\n'
                    '  "thm:alpha_bound": {\n'
                    '    "lean_spec": "theorem α_bound (x : Int) (hx : 0 ≤ x) : 1 ≤ x + 1 := by sorry",\n'
                    '    "sanity_checks": ["example : ∃ x : Int, 0 ≤ x := ⟨0, by omega⟩"]\n'
                    '  }\n'
                    '}\n',
                    encoding="utf-8",
                )
                try:
                    rc_hazard = cli.main(
                        [
                            "run",
                            str(hazard_tex),
                            "--specs",
                            str(hazard_specs),
                            "--config",
                            str(cfg_file),
                            "--out",
                            str(hazard_dir),
                            "--mode",
                            "autonomous",
                        ]
                    )
                    self.assertEqual(rc_hazard, 0)
                finally:
                    unfreeze_specs(hazard_dir)

                # 12. Stage 3.5 spec equivalence probe & Stage 5.5 deterministic proof minimization
                min_dir = Path(tmp) / "minimize_ws"
                min_tex = Path(tmp) / "min.tex"
                min_tex.write_text(
                    r"""\documentclass{article}
\title{Proof Minimization Check}
\begin{document}
\begin{theorem}[Nonnegative Square]\label{thm:sq_nonneg}
For all $a, b \in \mathbb{Z}$, $0 \le (a - b)^2$.
\end{theorem}
\end{document}
""",
                    encoding="utf-8",
                )
                bloated_proof = (
                    "theorem thm_sq_nonneg (a b : Int) : 0 ≤ (a - b) * (a - b) := by\n"
                    "  have dead1 : (1 : Int) = 1 := rfl\n"
                    "  have dead2 : a = a := rfl\n"
                    "  rcases Int.le_total 0 (a - b) with h | h\n"
                    "  · exact Int.mul_nonneg h h\n"
                    "  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h"
                )
                min_specs = Path(tmp) / "min_specs.json"
                min_specs.write_text(
                    '{\n'
                    '  "thm:sq_nonneg": {\n'
                    '    "lean_spec": "theorem thm_sq_nonneg (a b : Int) : 0 ≤ (a - b) * (a - b) := by sorry",\n'
                    '    "lean_proof": ' + json.dumps(bloated_proof) + ',\n'
                    '    "sanity_checks": []\n'
                    '  }\n'
                    '}\n',
                    encoding="utf-8",
                )
                try:
                    rc_min = cli.main(
                        [
                            "run",
                            str(min_tex),
                            "--specs",
                            str(min_specs),
                            "--config",
                            str(cfg_file),
                            "--out",
                            str(min_dir),
                            "--mode",
                            "autonomous",
                        ]
                    )
                    self.assertEqual(rc_min, 0)
                    sol_text = (min_dir / "Proofs" / "Solution.lean").read_text(encoding="utf-8")
                    # Dead lines MUST have been pruned by Stage 5.5!
                    self.assertNotIn("dead1", sol_text)
                    self.assertNotIn("dead2", sol_text)
                    bp_text = (min_dir / "blueprint.md").read_text(encoding="utf-8")
                    self.assertIn("5→3", bp_text)
                    ar_text = (min_dir / "AUDIT_REPORT.md").read_text(encoding="utf-8")
                    self.assertIn("Code Conciseness & Minimization Summary", ar_text)

                    # Stage 3.5 verify_spec_equivalence: definitional equivalence vs non-definitional collapse
                    eq_ok, _ = verify_spec_equivalence(
                        min_dir,
                        cfg,
                        "theorem t_old (x : Int) : let a := x; a = x := by sorry",
                        "theorem t_new (x : Int) : x = x := by sorry",
                        is_definition=False,
                    )
                    self.assertTrue(eq_ok)
                    # Non-definitional collapse (even between two provable theorems!) MUST be rejected
                    collapse_ok, _ = verify_spec_equivalence(
                        min_dir,
                        cfg,
                        "theorem t_old (x : Int) : x + 0 = x := by sorry",
                        "theorem t_new (x : Int) : x = x := by sorry",
                        is_definition=False,
                    )
                    self.assertFalse(collapse_ok)
                    neq_ok, _ = verify_spec_equivalence(
                        min_dir,
                        cfg,
                        "theorem t_old (x : Int) : x = 0 := by sorry",
                        "theorem t_new (x : Int) : x = x := by sorry",
                        is_definition=False,
                    )
                    self.assertFalse(neq_ok)
                finally:
                    unfreeze_specs(min_dir)
            finally:
                unfreeze_specs(out_dir)


if __name__ == "__main__":
    unittest.main()
