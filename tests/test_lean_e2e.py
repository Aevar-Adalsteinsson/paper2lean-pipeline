"""Real Lean 4 end-to-end tests: CLI, resume, verify, Sanity axioms, & exploit rejection."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from paper2lean import cli
from paper2lean.config import PipelineConfig
from paper2lean.formalizer import freeze_specs_manifest, unfreeze_specs, verify_spec_equivalence
from paper2lean.verifier import _maybe_sandbox_cmd, verify_lean_project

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


def _can_run_bwrap() -> bool:
    if not sys.platform.startswith("linux"):
        return False
    bwrap = shutil.which("bwrap")
    if not bwrap:
        return False
    proc = subprocess.run(
        [bwrap, "--ro-bind", "/", "/", "--unshare-net", "--die-with-parent", "--", "/bin/true"],
        capture_output=True,
        timeout=15,
        check=False,
    )
    return proc.returncode == 0


REQUIRE_BWRAP_TEST = os.environ.get("P2L_REQUIRE_BWRAP_TEST", "").strip().lower() in {
    "1",
    "true",
    "yes",
}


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

    @unittest.skipUnless(
        REQUIRE_BWRAP_TEST or (sys.platform.startswith("linux") and _can_run_bwrap()),
        "Linux bubblewrap (`bwrap`) user-namespace sandbox not available on this host",
    )
    def test_linux_bwrap_sandbox_end_to_end_and_local_dep_under_tmp(self) -> None:
        assert INSTALLED_TOOLCHAIN is not None
        self.assertTrue(
            _can_run_bwrap(),
            "P2L_REQUIRE_BWRAP_TEST=1 is set, but `bwrap --ro-bind / / --unshare-net -- /bin/true` failed.",
        )
        cfg_bwrap = PipelineConfig(
            lean_toolchain=INSTALLED_TOOLCHAIN,
            use_mathlib=False,
            enable_lean_explore=False,
            require_sandbox=True,
        )

        with tempfile.TemporaryDirectory(prefix="p2l_bwrap_e2e_") as tmp:
            t = Path(tmp)
            out_dir = t / "workspace"
            cfg_file = t / "bwrap_cfg.toml"
            cfg_file.write_text(
                f'[pipeline]\nmode = "autonomous"\nlean_toolchain = "{INSTALLED_TOOLCHAIN}"\n'
                f"[retrieval]\nenable_lean_explore = false\n"
                f"[verification]\nrequire_sandbox = true\n",
                encoding="utf-8",
            )
            try:
                # 1. Full autonomous CLI run + Stage 6 verification strictly inside Linux `bwrap`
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
                        "--mode",
                        "autonomous",
                    ]
                )
                self.assertEqual(rc_ok, 0, "Expected full pipeline with require_sandbox=true to succeed")

                rep = verify_lean_project(out_dir, cfg_bwrap)
                self.assertTrue(rep.accepted, f"bwrap verify failed: {rep.errors}")
                self.assertTrue(rep.sandboxed)
                self.assertTrue(rep.build_ok)
                self.assertTrue(rep.comparator_ok)
                self.assertTrue(rep.check_ok)
                self.assertTrue(rep.static_audit_ok)
                self.assertEqual(rep.raw_comparator_json.get("sandboxed"), True)
                self.assertEqual(rep.raw_check_json.get("sandboxed"), True)
                self.assertTrue(
                    set(rep.axioms_used).issubset({"propext", "Classical.choice", "Quot.sound"}),
                    rep.axioms_used,
                )

                # 2. Verify real OS-level `bwrap` read-only confinement on workspace and `ro_lake=True`
                pwn_ws = out_dir / "pwn_should_fail.txt"
                ro_ws_cmd = _maybe_sandbox_cmd(
                    ["/bin/sh", "-c", f"touch '{pwn_ws}'"],
                    out_dir,
                    use_bwrap=True,
                    ro_lake=False,
                )
                self.assertNotEqual(
                    subprocess.run(ro_ws_cmd, capture_output=True, check=False).returncode, 0
                )
                self.assertFalse(pwn_ws.exists())

                pwn_lake_ro = out_dir / ".lake" / "pwn_ro_lake.txt"
                ro_lake_cmd = _maybe_sandbox_cmd(
                    ["/bin/sh", "-c", f"touch '{pwn_lake_ro}'"],
                    out_dir,
                    use_bwrap=True,
                    ro_lake=True,
                )
                self.assertNotEqual(
                    subprocess.run(ro_lake_cmd, capture_output=True, check=False).returncode, 0
                )
                self.assertFalse(pwn_lake_ro.exists())

                # 3. Verify Stage 3.5 `verify_spec_equivalence` inside real `bwrap`
                eq_ok, eq_msg = verify_spec_equivalence(
                    out_dir,
                    cfg_bwrap,
                    "theorem t_old (x : Int) : let a := x; a = x := by sorry",
                    "theorem t_new (x : Int) : x = x := by sorry",
                    is_definition=False,
                )
                self.assertTrue(eq_ok, eq_msg)

                # 4. Verify `/tmp`-hosted local `path` `[[require]]` dependency builds & verifies
                #    inside real `bwrap`, and post-freeze edits to the local dep are rejected!
                dep_dir = t / "mylib"
                dep_dir.mkdir()
                (dep_dir / "lean-toolchain").write_text(f"{INSTALLED_TOOLCHAIN}\n", encoding="utf-8")
                (dep_dir / "lakefile.toml").write_text(
                    'name = "MyLib"\n[[lean_lib]]\nname = "MyLib"\n',
                    encoding="utf-8",
                )
                mylib_lean = dep_dir / "MyLib.lean"
                mylib_lean.write_text("def doublePos (n : Nat) : Nat := 2 * n + 1\n", encoding="utf-8")

                ws_dep = t / "ws_dep"
                (ws_dep / "Specs").mkdir(parents=True)
                (ws_dep / "Proofs").mkdir(parents=True)
                (ws_dep / "lean-toolchain").write_text(f"{INSTALLED_TOOLCHAIN}\n", encoding="utf-8")
                (ws_dep / "lakefile.toml").write_text(
                    'name = "DepWs"\n'
                    'defaultTargets = ["Proofs"]\n'
                    "[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
                    f'[[require]]\nname = "MyLib"\npath = "{dep_dir.as_posix()}"\n'
                    '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                    encoding="utf-8",
                )
                (ws_dep / "lake-manifest.json").write_text(
                    json.dumps(
                        {
                            "version": "1.1.0",
                            "packagesDir": ".lake/packages",
                            "lakeDir": ".lake",
                            "name": "DepWs",
                            "packages": [
                                {
                                    "type": "path",
                                    "name": "MyLib",
                                    "dir": dep_dir.as_posix(),
                                    "configFile": "lakefile.toml",
                                    "subDir": None,
                                }
                            ],
                        },
                        indent=2,
                    )
                    + "\n",
                    encoding="utf-8",
                )
                (ws_dep / "Specs.lean").write_text(
                    "import Specs.Defs\nimport Specs.Challenge\nimport Specs.Sanity\n", encoding="utf-8"
                )
                (ws_dep / "Specs" / "Defs.lean").write_text(
                    "import MyLib\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n",
                    encoding="utf-8",
                )
                (ws_dep / "Specs" / "Challenge.lean").write_text(
                    "import Specs.Defs\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
                    "theorem thm_double_pos (n : Nat) : 1 ≤ doublePos n := by sorry\n",
                    encoding="utf-8",
                )
                (ws_dep / "Specs" / "Sanity.lean").write_text(
                    "import Specs.Defs\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
                    "theorem _p2l_sanity_1 : doublePos 2 = 5 := rfl\n",
                    encoding="utf-8",
                )
                (ws_dep / "Proofs.lean").write_text("import Proofs.Solution\n", encoding="utf-8")
                (ws_dep / "Proofs" / "Solution.lean").write_text(
                    "import Specs.Defs\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
                    "theorem thm_double_pos (n : Nat) : 1 ≤ doublePos n := by\n"
                    "  simp [doublePos]\n",
                    encoding="utf-8",
                )
                (ws_dep / "comparator.json").write_text(
                    json.dumps(
                        {
                            "challenge_module": "Specs.Challenge",
                            "solution_module": "Proofs.Solution",
                            "theorem_names": ["thm_double_pos"],
                            "definition_names": [],
                            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                        },
                        indent=2,
                    )
                    + "\n",
                    encoding="utf-8",
                )
                try:
                    _, dep_digests = freeze_specs_manifest(ws_dep)
                    rep_dep = verify_lean_project(ws_dep, cfg_bwrap, expected_digests=dep_digests)
                    self.assertTrue(rep_dep.accepted, f"bwrap local-dep verify failed: {rep_dep.errors}")
                    self.assertTrue(rep_dep.sandboxed)

                    # Post-freeze mutation of external local dep -> REJECTED!
                    mylib_lean.write_text("def doublePos (_ : Nat) : Nat := 1\n", encoding="utf-8")
                    rep_tamper = verify_lean_project(ws_dep, cfg_bwrap, expected_digests=dep_digests)
                    self.assertFalse(rep_tamper.accepted)
                    self.assertTrue(any("FROZEN_SPEC_TAMPERED" in e for e in rep_tamper.errors), rep_tamper.errors)
                finally:
                    unfreeze_specs(ws_dep)
            finally:
                unfreeze_specs(out_dir)


if __name__ == "__main__":
    unittest.main()
