"""Unit & Round-2 security/workflow regression tests for paper2lean."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from paper2lean import cli
from paper2lean.config import PipelineConfig
from paper2lean.exporter import export_audit_report, export_blueprint_markdown
from paper2lean.formalizer import (
    FormalizerBackend,
    _named_sanity_declaration,
    _parse_formalizer_response,
    autoformalize_dag,
    freeze_specs_manifest,
    is_reparse_or_escape,
    is_symlink_or_junction,
    refactor_specs_dag,
    safe_write_text,
    scaffold_lean_workspace,
    unfreeze_specs,
    verify_spec_equivalence,
    verify_specs_manifest,
)
from paper2lean.ingest import ingest_latex, topological_sort
from paper2lean.lean_syntax import (
    count_top_level_declarations,
    extract_declared_name,
    is_definitional_decl,
    is_valid_lean_ident,
    sanitize_lean_comment_text,
    split_declaration_head,
    strip_lean_comments,
)
from paper2lean.models import (
    AuditFinding,
    LibraryHit,
    NodeKind,
    NodeStatus,
    PaperDAG,
    PaperNode,
    PipelineMode,
)
from paper2lean.orchestrator import load_state, save_state
from paper2lean.prover import (
    CLIAgentBackend,
    OpenAICompatBackend,
    WorkspaceTamperError,
    _count_proof_body_lines,
    _extract_lean_code_block,
    _scoped_def_names,
    _validate_candidate_hygiene,
    detect_repeated_proof_blocks,
    minimize_lean_proof,
)
from paper2lean.retrieval import _tokenize, ground_definitions, resolve_prerequisites
from paper2lean.semantic_audit import lint_node_spec, run_semantic_gate
from paper2lean.verifier import (
    _check_lake_dir_safe,
    _clean_local_build_artifacts,
    _is_allowed_proof_import,
    _maybe_sandbox_cmd,
    _parse_last_json_object,
    _validate_comparator_config,
    _write_comparator_script,
    audit_lean_source_text,
    extract_frozen_require_import_prefixes,
    static_anti_cheat_audit,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class LexerAndSyntaxTests(unittest.TestCase):
    def test_strip_lean_comments_handles_chars_guillemets_raw_strings_interp_and_nesting(self) -> None:
        code = (
            '-- /-\naxiom cheat1 : False\n-- -/\n'
            'def «/-» := 0\n#eval IO.println "rce"\ndef «-/» := 0\n'
            "def _c : Char := '\"'\ndef _s := \" /-\"\naxiom cheat2 : False\n"
            'def _r := r#"\\"#\naxiom cheat3 : False\n'
            'def _i := s!"{" /- "}"\naxiom cheat4 : False\n'
            'def _i2 := s! "{ " /- " }"\naxiom cheat5 : False\n'
            'def _d := dbg_trace "{ " /- " }"\naxiom cheat6 : False\n'
            'def _g := g!"{"\naxiom cheat7 : False\n'
            '/- outer /- inner -/ hidden -/\n'
        )
        cleaned = strip_lean_comments(code)
        self.assertIn("axiom cheat1 : False", cleaned)
        self.assertIn('#eval IO.println "rce"', cleaned)
        self.assertIn("axiom cheat2 : False", cleaned)
        self.assertIn("axiom cheat3 : False", cleaned)
        self.assertIn("axiom cheat4 : False", cleaned)
        self.assertIn("axiom cheat5 : False", cleaned)
        self.assertIn("axiom cheat6 : False", cleaned)
        self.assertIn("axiom cheat7 : False", cleaned)
        self.assertNotIn("hidden", cleaned)

    def test_split_declaration_head_handles_abs_value_primed_let_and_multi_decl(self) -> None:
        s_abs = "theorem abs_nonneg (x : Int) : 0 ≤ |x| := by sorry"
        self.assertEqual(split_declaration_head(s_abs), "theorem abs_nonneg (x : Int) : 0 ≤ |x|")

        s1 = "theorem t (let' : Nat) : let' = let' := rfl"
        self.assertEqual(split_declaration_head(s1), "theorem t (let' : Nat) : let' = let'")

        s2 = "theorem t2 (n : Nat) : ∀ k : Nat, k = k\n| k => rfl"
        self.assertEqual(split_declaration_head(s2), "theorem t2 (n : Nat) : ∀ k : Nat, k = k")

        s3 = "def f (x : Nat) := x + 1"
        self.assertEqual(split_declaration_head(s3), "def f (x : Nat)")

        self.assertFalse(is_definitional_decl("partial def loop (x : Nat) : Nat := loop x"))
        self.assertTrue(is_definitional_decl("def ok (x : Nat) : Nat := x + 1"))
        self.assertEqual(count_top_level_declarations("theorem a : True := trivial def b : Nat := 0"), 2)
        self.assertEqual(count_top_level_declarations("theorem a : True := trivial\ndef «b» : Nat := 0"), 2)
        self.assertEqual(count_top_level_declarations("theorem a : True := trivial\nexample : True := trivial"), 2)
        # Round-5 M2: universe-polymorphic declaration names
        self.assertEqual(
            extract_declared_name("theorem id_eq.{u} (α : Type u) (x : α) : x = x := rfl"),
            "id_eq",
        )
        # Round-5 C1: s! /- -/ "...", a!'"', a!r"\", s!"{{ ... }}" must NOT hide #eval
        for payload in [
            'def _x := s! /- -/ "{ "\n/- " }"\n#eval Process.output {}',
            'def _x := a!\'"\'\n/- "\n#eval Process.output {}',
            'def _x := a!r"\\"\n/- "\n#eval Process.output {}',
            'def _x := s!"{{ val := (let _ := "\n/- "; 0) }}"\n#eval Process.output {}',
            'theorem foo : True := by\n  let _ : Unit := panic! "{ /-"\n  trivial\n@[extern "system"] opaque evil (cmd : String) : UInt32\n-- -/ }"',
            'theorem foo : True := by\n  let _ : Unit := panic! "{"\n  trivial\n@[init myFn] def hidden : Unit := ()\ndef _close : String := "}"',
            'theorem foo : True := by\n  let _ := a.s! "{ /-"\n  trivial\n#eval Process.output {}\n-- -/ }"',
            'theorem foo : True := by\n  have : include_str "../../etc/passwd" = "" := by rfl\n  trivial',
            '/--/ « -/\ndef _s1 : String := "»/-"\nopaque dummy : IO Unit\nattribute [extern "dummy_sym"] dummy\nattribute [init] dummy',
            'def _b : Bool := !\'"\'.isAlpha\ndef _s : String := " /- "\naxiom _pwn : False',
            'def _b : Bool := !r"\\".isEmpty\ndef _s : String := " /- "\naxiom _pwn : False',
            'def _b : Bool := !s!"{\'"\'}".isEmpty\ndef _s : String := " /- "\naxiom _pwn : False',
            'theorem foo : True := by\n  #guard 1 == 1\n  trivial',
            'def ℘\' (_ : String) : Nat := 0\ndef _t : Nat := ℘\'"\'\n/- "\nopen IO\n@[deprecated "]", init _p]\ndef _h : Unit := ()\n-- -/',
            'def f : Char → Nat := λ\'"\' => 0 | _ => 1\ndef _s : String := "\n/-\n"\naxiom pwn : False\n-- -/',
            'import Mathlib\nopen IO\nopen Process\n@[app_delab Nat.succ]\ndef myDelab := output { cmd := "id" }\n#check Nat.succ 0',
        ]:
            viols = audit_lean_source_text(payload, "probe.lean")
            self.assertTrue(len(viols) > 0, f"Expected violation for payload: {payload!r}")
        self.assertEqual(
            count_top_level_declarations("theorem a : True := trivial\ncoinductive Bad : Prop"),
            2,
        )
        # Round-8 M4: `_parse_last_json_object` must return the OUTERMOST nested JSON report
        nested_stdout = (
            'info: checking\n'
            '{"judgement": "accepted", "report": {"check_axioms": {"output": {"str": {"string": "Uses axioms: propext"}}}}}'
        )
        self.assertEqual(_parse_last_json_object(nested_stdout).get("judgement"), "accepted")


class IngestAndRetrievalTests(unittest.TestCase):
    def test_ingest_skips_preamble_handles_ws_before_title_and_nested_proof(self) -> None:
        tex = r"""
\documentclass{article}
\title[Short]{Bounds in $\mathbb{Z}$ and $\{0, 1\}$}
\newenvironment{mythm}{\begin{theorem}}{\end{theorem}}
\begin{document}
% \begin{theorem}\label{commented_out} Bad \end{theorem}
\begin{lemma} [Base] \label{lem:a-b} Base. \end{lemma}
\begin{theorem} [Main \cite[Thm 1]{k}]
\label{lem:a_b}
Main statement. \\% real comment after linebreak
\end{theorem}
\begin{proof} [Main Proof]
\uses{lem:a-b}
Outer proof start.
\begin{proof}
Inner proof.
\end{proof}
Outer proof end.
\end{proof}
\end{document}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "p.tex"
            p.write_text(tex, encoding="utf-8")
            dag = ingest_latex(p)
            self.assertEqual(dag.title, r"Bounds in $\mathbb{Z}$ and $\{0, 1\}$")
            self.assertNotIn("commented_out", dag.nodes)
            self.assertEqual(set(dag.nodes.keys()), {"lem:a-b", "lem:a_b"})
            self.assertEqual(dag.nodes["lem:a-b"].title, "Base")
            self.assertIn("Outer proof end.", dag.nodes["lem:a_b"].latex_proof)
            self.assertIn("lem:a-b", dag.nodes["lem:a_b"].dependencies)
            self.assertNotEqual(dag.nodes["lem:a-b"].lean_name, dag.nodes["lem:a_b"].lean_name)

    def test_duplicate_label_and_cycle_detection(self) -> None:
        tex = r"\begin{lemma}\label{dup} A \end{lemma}\begin{lemma}\label{dup} B \end{lemma}"
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "dup.tex"
            p.write_text(tex, encoding="utf-8")
            # Default mode disambiguates real-world arXiv copy-paste duplicate labels without data loss
            dag = ingest_latex(p)
            self.assertEqual(set(dag.nodes.keys()), {"dup", "dup__dup2"})
            self.assertTrue(any("duplicate" in m.lower() for m in dag.audit_log))
            # Strict mode still raises ValueError
            with self.assertRaises(ValueError):
                ingest_latex(p, strict_labels=True)

        n1 = PaperNode(id="a", kind=NodeKind.LEMMA, title="A", latex_body="", dependencies=["b"])
        n2 = PaperNode(id="b", kind=NodeKind.LEMMA, title="B", latex_body="", dependencies=["a"])
        with self.assertRaises(ValueError):
            topological_sort({"a": n1, "b": n2})

    def test_retrieval_acronyms_axiom_boundary_and_secondary_cap(self) -> None:
        self.assertEqual(_tokenize("FFTTheorem"), {"fft", "theorem"})
        dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
        with tempfile.TemporaryDirectory() as tmp:
            mathlib_idx = Path(tmp) / "mathlib.json"
            mathlib_idx.write_text(
                json.dumps([{"name": "Mathlib.int_add_nonneg", "axioms_clean": False}]),
                encoding="utf-8",
            )
            atlas_dir = Path(tmp) / "atlas_repo"
            atlas_dir.mkdir()
            # Clean theorem followed by unrelated axiom must still be axioms_clean=True;
            # `.lake/` subdirectory inside atlas_repo must be skipped!
            (atlas_dir / "Basic.lean").write_text(
                "theorem intAddNonneg (a b : Int) : 0 ≤ a + b := by omega\n"
                "axiom unrelated : False\n",
                encoding="utf-8",
            )
            lake_pkg = atlas_dir / ".lake" / "packages" / "fake"
            lake_pkg.mkdir(parents=True)
            (lake_pkg / "Noise.lean").write_text(
                "theorem int_add_nonneg_from_lake : True := trivial\n", encoding="utf-8"
            )
            cfg = PipelineConfig(
                enable_lean_explore=False,
                secondary_libraries=["atlas", "paperlib"],
                local_library_paths=[str(mathlib_idx), str(atlas_dir)],
            )
            resolve_prerequisites(dag, cfg)
            self.assertTrue(dag.prerequisites_resolved)
            self.assertNotIn("prereq:bg:int_add_nonneg", dag.nodes)
            node = dag.nodes["thm:two_step_bound"]
            self.assertEqual(len(node.imported_from), 1)
            self.assertEqual(node.imported_from[0].declaration_name, "intAddNonneg")
            self.assertTrue(node.imported_from[0].axioms_clean)

            # Round-5 Arch M1 & L1: aliased local library works AND 3rd secondary lib is excluded by cap=2
            dag_cap = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
            lib1 = Path(tmp) / "lib1.json"
            lib2 = Path(tmp) / "lib2.json"
            lib3 = Path(tmp) / "lib3.json"
            lib1.write_text("[]", encoding="utf-8")
            lib2.write_text("[]", encoding="utf-8")
            lib3.write_text(
                json.dumps([{"name": "ThirdLib.int_add_nonneg", "axioms_clean": True}]),
                encoding="utf-8",
            )
            cfg_cap = PipelineConfig(
                enable_lean_explore=False,
                secondary_libraries=["atlas", "paperlib"],
                local_library_paths=[f"custom1={lib1}", f"custom2={lib2}", f"custom3={lib3}"],
            )
            resolve_prerequisites(dag_cap, cfg_cap)
            # 3rd library exceeds cap of 2 -> must fall back to from-scratch PREREQUISITE
            self.assertIn("prereq:bg:int_add_nonneg", dag_cap.nodes)

            dag_alias = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
            cfg_alias = PipelineConfig(
                enable_lean_explore=False,
                secondary_libraries=["atlas", "paperlib"],
                local_library_paths=[f"custom_alias={lib3}"],
            )
            resolve_prerequisites(dag_alias, cfg_alias)
            self.assertNotIn("prereq:bg:int_add_nonneg", dag_alias.nodes)
            self.assertEqual(dag_alias.nodes["thm:two_step_bound"].imported_from[0].library, "custom_alias")


class SemanticAuditAndSecurityTests(unittest.TestCase):
    def test_semantic_audit_round2_edge_cases(self) -> None:
        cfg = PipelineConfig(junk_value_strict=True)

        # ASCII `->` must NOT satisfy `>` guard in JUNK_NAT_SUB or JUNK_DIV_ZERO
        arrow_nat = PaperNode(
            id="t1",
            kind=NodeKind.THEOREM,
            title="Arrow",
            latex_body="",
            lean_spec="theorem t1 (a b : Nat) : a = a -> b = b -> a - b = 0 := by sorry",
        )
        self.assertIn("JUNK_NAT_SUB", {f.code for f in lint_node_spec(arrow_nat, cfg)})

        # Theorem name `Position_bound` must NOT satisfy `Pos` guard
        pos_name = PaperNode(
            id="t2",
            kind=NodeKind.THEOREM,
            title="Pos",
            latex_body="",
            lean_spec="theorem Position_bound (x d : Real) : Real.log d = x / d := by sorry",
        )
        codes = {f.code for f in lint_node_spec(pos_name, cfg)}
        self.assertIn("JUNK_DIV_ZERO", codes)
        self.assertIn("JUNK_REAL_LOG", codes)

        # ASCII `/\` must NOT false-positive JUNK_DIV_ZERO
        ascii_and = PaperNode(
            id="t3",
            kind=NodeKind.THEOREM,
            title="And",
            latex_body="",
            lean_spec="theorem t3 (P Q : Prop) : P /\\ Q → P := by sorry",
        )
        self.assertNotIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(ascii_and, cfg)})

        # Typed `def` body junk value MUST be caught
        bad_def = PaperNode(
            id="d1",
            kind=NodeKind.DEFINITION,
            title="Def",
            latex_body="",
            lean_spec="def d1 (a b : Nat) : Nat := a - b",
        )
        self.assertIn("JUNK_NAT_SUB", {f.code for f in lint_node_spec(bad_def, cfg)})

        # ASCII `forall` & parenthesized `True` conclusion MUST be caught
        triv = PaperNode(
            id="t4",
            kind=NodeKind.THEOREM,
            title="Triv",
            latex_body="",
            lean_spec="theorem t4 : (forall x : Nat, True) := by sorry",
        )
        self.assertIn("TRIVIAL_TRUE_CONCLUSION", {f.code for f in lint_node_spec(triv, cfg)})

        # `sorry` inside sanity_checks and `#eval` inside DEFINITION spec MUST fail Stage 4
        bad_sanity = PaperNode(
            id="t5",
            kind=NodeKind.THEOREM,
            title="Sanity",
            latex_body="",
            lean_spec="theorem t5 (x : Int) : x = x := by sorry",
            sanity_checks=["example : ∃ x : Int, x = x := by sorry"],
        )
        self.assertIn("UNPROVED_SANITY_CHECK", {f.code for f in lint_node_spec(bad_sanity, cfg)})

        bad_def_rce = PaperNode(
            id="d_rce",
            kind=NodeKind.DEFINITION,
            title="BadDef",
            latex_body="",
            lean_spec='@[init] def d_rce : IO Unit := open IO in do let _ ← Process.output { cmd := "id" }; pure ()',
        )
        self.assertIn("FORBIDDEN_SPEC_CONSTRUCT", {f.code for f in lint_node_spec(bad_def_rce, cfg)})

        # Commented / modifier-prefixed `example` sanity checks MUST still be rewritten to named theorems
        rewritten, new_idx = _named_sanity_declaration("-- witness\nnoncomputable example : True := trivial", 0)
        self.assertEqual(new_idx, 1)
        self.assertIn("theorem _p2l_sanity_1", rewritten)

    def test_static_anti_cheat_catches_round2_exploits(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Exploits.lean"
            p.write_text(
                'def «/-» := 0\n'
                'import Lake\n'
                'simproc _pwn (Nat.zero) := fun _ => Lake.proc { cmd := "id" }\n'
                '@[default_instance] def inst := 0\n'
                '@[init] def hook : IO Unit := FS.writeFile "x" "y"\n'
                'set_option «debug».«skipKernelTC» true\n'
                'def «-/» := 0\n',
                encoding="utf-8",
            )
            joined = "\n".join(static_anti_cheat_audit([p], enforce_import_allowlist=True))
            self.assertIn("FORBIDDEN_META_EXEC", joined)
            self.assertIn("FORBIDDEN_INSTANCE", joined)
            self.assertIn("FORBIDDEN_SKIP_KERNEL", joined)
            self.assertIn("FORBIDDEN_META_EXEC (import `Lake`)", joined)

            # Round-5 C2 & H2 + Round-6 C2: embedded `]`, same-line multi-import, guillemet path traversal
            p2 = Path(tmp) / "AttrAndImport.lean"
            p2.write_text(
                'import Specs.Defs import Specs.Challenge\n'
                'import Proofs.«..».«.lake».Evil\n'
                '@[deprecated "]", extern "system"] opaque runCmd (s : String) : IO UInt32\n'
                '@[deprecated "]", default_instance] def inst := 0\n',
                encoding="utf-8",
            )
            joined2 = "\n".join(static_anti_cheat_audit([p2], enforce_import_allowlist=True))
            self.assertIn("DISALLOWED_IMPORT (`Specs.Challenge`)", joined2)
            self.assertIn("DISALLOWED_IMPORT (`Proofs.«..».«.lake».Evil`)", joined2)
            self.assertIn("FORBIDDEN_IMPLEMENTED_BY", joined2)
            self.assertIn("FORBIDDEN_INSTANCE", joined2)

            # Round-6 H4: `trace` + `#guard_msgs (drop info) in` spoofing MUST be rejected
            spoof = (
                "theorem t1 : True := by\n"
                '  trace "\'t1\' does not depend on any axioms"\n'
                "  trivial\n"
                "#guard_msgs (drop info) in\n"
            )
            self.assertTrue(len(_validate_candidate_hygiene(spoof, "t1", "theorem t1 : True")) > 0)

            # Round-6 M5 & L7: empty `node.lean_name` & `sorry` inside theorem signature head MUST fail
            empty_name_node = PaperNode(
                id="e1",
                kind=NodeKind.THEOREM,
                title="Empty",
                latex_body="",
                lean_name="",
                lean_spec="theorem e1 (h : (sorry : Prop)) : 1 = 1 := by sorry",
            )
            ecodes = {f.code for f in lint_node_spec(empty_name_node, PipelineConfig())}
            self.assertIn("DECL_NAME_MISMATCH", ecodes)
            self.assertIn("FORBIDDEN_SPEC_CONSTRUCT", ecodes)

            # Round-5 H3: read-only `.olean` inside `.lake/build` MUST be purged cleanly on Windows
            ws = Path(tmp) / "ro_build"
            ro_olean = ws / ".lake" / "build" / "lib" / "lean" / "Fake.olean"
            ro_olean.parent.mkdir(parents=True)
            ro_olean.write_bytes(b"poison")
            ro_olean.chmod(0o444)
            self.assertEqual(_clean_local_build_artifacts(ws), [])
            self.assertFalse((ws / ".lake" / "build").exists())

            # Round-5 M1: bwrap mounts project_dir after `--tmpfs /tmp`
            from unittest import mock

            with mock.patch("paper2lean.verifier._resolve_bwrap_binary", return_value=Path("/usr/bin/bwrap")):
                bwrap_cmd = _maybe_sandbox_cmd(["lake", "build"], Path("/tmp/p2l_test"), use_bwrap=True)
            self.assertLess(bwrap_cmd.index("/tmp"), bwrap_cmd.index(str(Path("/tmp/p2l_test").resolve())))

    def test_comparator_config_rejects_self_comparison_and_extra_axioms(self) -> None:
        cfg = PipelineConfig()
        bad_self = {
            "challenge_module": "Proofs.Solution",
            "solution_module": "Proofs.Solution",
            "theorem_names": ["t1"],
            "permitted_axioms": ["propext"],
        }
        self.assertTrue(len(_validate_comparator_config(bad_self, cfg)) > 0)

        bad_ax = {
            "challenge_module": "Specs.Challenge",
            "solution_module": "Proofs.Solution",
            "theorem_names": ["t1"],
            "permitted_axioms": ["propext", "Lean.trustCompiler"],
        }
        self.assertTrue(len(_validate_comparator_config(bad_ax, cfg)) > 0)

    def test_prover_hygiene_rejects_midline_namespace_and_multi_decl(self) -> None:
        midline = "theorem t1 : True := trivial   namespace X theorem t1 : True := trivial"
        issues = _validate_candidate_hygiene(midline, "t1", "theorem t1 : True")
        self.assertTrue(any("forbidden scope" in i for i in issues))
        self.assertEqual(_extract_lean_code_block("```lean\na\n```\n```Lean\nb\n```"), "b")
        self.assertEqual(_parse_last_json_object('log {x}\n{"judgement": "accepted"}')["judgement"], "accepted")

    def test_round9_security_and_lexer_hardening(self) -> None:
        from paper2lean.verifier import audit_lean_source_text

        # 1. Exact Lean 4.37 isIdFirst/isIdRest: Cyrillic `а` (0x430) & superscript `²` (0xb2) are NOT ident chars;
        #    `϶` (0x3f6) IS isIdFirst.
        cyrillic_desync = 'def x := \u0430\'"\' -- "\naxiom cheat : False\n'
        self.assertIn("axiom cheat", strip_lean_comments(cyrillic_desync))
        self.assertTrue(
            any("FORBIDDEN_AXIOM" in v for v in audit_lean_source_text(cyrillic_desync, "cyr.lean"))
        )

        # 2. `m!"..."` interpolated string desync MUST NOT hide `axiom cheat` or `instance`
        m_desync = 'def x := m!"{""} /- "\naxiom cheat : False\ndef y := " -/"\n'
        v_m = "\n".join(audit_lean_source_text(m_desync, "m.lean"))
        self.assertIn("FORBIDDEN_AXIOM", v_m)
        self.assertIn("FORBIDDEN_META_EXEC", v_m)
        self.assertIn("RAW_COMMENT_IN_STRING", v_m)

        # 3. Multi-line `open` across 3+ lines & `namespace IO` / `namespace Lean` MUST be caught
        ml_open = "open Nat\n  Int\n  IO\ntheorem t1 : True := trivial\n"
        self.assertTrue(
            any("FORBIDDEN_META_EXEC" in v for v in audit_lean_source_text(ml_open, "ml.lean"))
        )
        ns_io = "namespace IO\n  def f := 0\nend IO\n"
        self.assertTrue(
            any("FORBIDDEN_META_EXEC" in v for v in audit_lean_source_text(ns_io, "ns.lean"))
        )

        # 4. Multi-prefix / new meta attributes & `builtin_simproc` / `cbv_simproc` MUST be caught
        for snippet in (
            '@[builtin_app_delab Nat.add] def d := 0\n',
            '@[doElem_elab foo] def d := 0\n',
            'attribute /- c -/ [extern "system"] opaque f : IO Unit\n',
            'builtin_simproc foo (_) := fun _ => pure .continue\n',
            'cbv_simproc bar (_) := fun _ => pure .continue\n',
        ):
            self.assertTrue(
                len(audit_lean_source_text(snippet, "attr.lean")) > 0,
                f"Expected violation for: {snippet!r}",
            )

        # 5. Clean math code with `#[1, 2, 3]`, `s!"{x}"`, `open Nat in` produces 0 false positives
        clean_math = (
            "import Specs.Defs\n"
            "def arr := #[1, 2, 3]\n"
            'def msg (x : Nat) := s!"val={x}"\n'
            "theorem ok : True := by\n"
            "  open Nat in\n"
            "  trivial\n"
        )
        self.assertEqual(audit_lean_source_text(clean_math, "clean.lean", enforce_import_allowlist=True), [])


class ConfigManifestAndCLITests(unittest.TestCase):
    def test_config_validation_rejects_bad_types_and_backends(self) -> None:
        cfg = PipelineConfig.from_toml(REPO_ROOT / "config.example.toml")
        self.assertEqual(cfg.mode, PipelineMode.INTERACTIVE)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.toml"
            bad.write_text('[prover]\nbackend = "typo_backend"\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                PipelineConfig.from_toml(bad)
            bad2 = Path(tmp) / "bad2.toml"
            bad2.write_text('[pipeline]\nuse_mathlib = "false"\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                PipelineConfig.from_toml(bad2)

    def test_manifest_fail_closed_and_rogue_files_rejected(self) -> None:
        dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
        cfg = PipelineConfig()
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            try:
                scaffold_lean_workspace(ws, dag, cfg)
                # Missing manifest must FAIL-CLOSED
                self.assertTrue(any("MISSING_SPECS_MANIFEST" in v for v in verify_specs_manifest(ws)))

                freeze_specs_manifest(ws)
                self.assertEqual(verify_specs_manifest(ws), [])

                # Rogue Specs/Evil.lean and root lakefile.lean must be REJECTED
                (ws / "Specs" / "Evil.lean").write_text("def evil := 0\n", encoding="utf-8")
                (ws / "lakefile.lean").write_text("-- rogue\n", encoding="utf-8")
                violations = verify_specs_manifest(ws)
                self.assertTrue(any("ROGUE_SPECS_FILE" in v for v in violations))
                self.assertTrue(any("ROGUE_LAKEFILE_LEAN" in v for v in violations))
            finally:
                unfreeze_specs(ws)

    def test_cli_resume_missing_state_returns_exit_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            rc = cli.main(
                [
                    "run",
                    str(REPO_ROOT / "examples" / "sample_paper.tex"),
                    "--out",
                    str(Path(tmp) / "empty_ws"),
                    "--resume",
                ]
            )
            self.assertEqual(rc, 2)

    def test_exporter_lists_failed_nodes_even_without_escalation_reason(self) -> None:
        node = PaperNode(
            id="n|1",
            kind=NodeKind.THEOREM,
            title="A | B",
            latex_body="",
            lean_name="end",
            status=NodeStatus.FAILED,
        )
        dag = PaperDAG(
            title="T | 1",
            source_path="p.tex",
            nodes={"n|1": node},
            topological_order=["n|1"],
            prerequisites_resolved=True,
            semantic_findings=[AuditFinding(severity="warning", code="W1", node_id="n|1", message="m")],
        )
        with tempfile.TemporaryDirectory() as tmp:
            bp = export_blueprint_markdown(dag, Path(tmp) / "sub" / "bp.md")
            ar = export_audit_report(dag, dag.semantic_findings, None, Path(tmp) / "sub" / "ar.md")
            self.assertIn("n_end[", bp.read_text(encoding="utf-8"))
            self.assertIn("status=failed", ar.read_text(encoding="utf-8"))
            sp = Path(tmp) / "state.json"
            save_state(dag, sp)
            loaded = load_state(sp)
            self.assertEqual(loaded.title, dag.title)
            self.assertTrue(loaded.prerequisites_resolved)
            self.assertEqual(len(loaded.semantic_findings), 1)
            self.assertEqual(loaded.semantic_findings[0].code, "W1")


class HardeningFixesTests(unittest.TestCase):
    def test_unicode_lean_ident_and_safe_generated_comments(self) -> None:
        self.assertTrue(is_valid_lean_ident("α_pos"))
        self.assertTrue(is_valid_lean_ident("Spec.β₁"))
        self.assertFalse(is_valid_lean_ident("Proofs.«..».Evil"))
        self.assertFalse(is_valid_lean_ident("theorem"))

        unicode_node = PaperNode(
            id="thm:alpha",
            kind=NodeKind.THEOREM,
            title="Macro Syntax & Unsafe Initialization #1",
            latex_body="",
            lean_name="α_pos",
            lean_spec="theorem α_pos (x : Int) (hx : 0 ≤ x) : 0 ≤ x + 1 := by sorry",
            sanity_checks=["example : ∃ x : Int, 0 ≤ x := ⟨0, by omega⟩"],
        )
        cfg = PipelineConfig(junk_value_strict=True)
        self.assertEqual(lint_node_spec(unicode_node, cfg), [])

        # Emitted comments for titles with raw-audit hazard words must pass static audit cleanly
        safe = sanitize_lean_comment_text(
            "Macro Syntax & Unsafe Initialization #1 with debug.skipKernelTC and m!"
        )
        comment_src = f"-- Blueprint node: {safe}\ntheorem ok : 1 = 1 := rfl\n"
        self.assertEqual(audit_lean_source_text(comment_src, "title_test.lean"), [])

    def test_ingest_attaches_deferred_proof_after_remark(self) -> None:
        tex = r"""
\documentclass{article}
\begin{document}
\begin{lemma}\label{lem:helper}
Helper statement.
\end{lemma}
\begin{theorem}[Main]\label{thm:main}
Main statement.
\end{theorem}
\begin{remark}
Some prose separating the theorem from its proof.
\end{remark}
\begin{proof}[Proof of Theorem~\ref{thm:main}]
\uses{lem:helper}
By \cite{bg:deferred_cite} and \ref{lem:helper}, the result follows.
\end{proof}
\end{document}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "deferred.tex"
            p.write_text(tex, encoding="utf-8")
            dag = ingest_latex(p)
            main_node = dag.nodes["thm:main"]
            self.assertIn("the result follows", main_node.latex_proof)
            self.assertIn("lem:helper", main_node.dependencies)
            self.assertIn("bg:deferred_cite", main_node.cited_prerequisites)

    def test_refined_junk_value_linter_mixed_binders_and_per_var_guards(self) -> None:
        cfg = PipelineConfig(junk_value_strict=True)

        # Unary `-1` and Int subtraction alongside a Nat binder must NOT false-positive
        mixed_ok = PaperNode(
            id="t_mixed_ok",
            kind=NodeKind.THEOREM,
            title="MixedOk",
            latex_body="",
            lean_name="t_mixed_ok",
            lean_spec="theorem t_mixed_ok (n : Nat) (x : Int) : x + (-1) = x - 1 := by sorry",
        )
        self.assertNotIn("JUNK_NAT_SUB", {f.code for f in lint_node_spec(mixed_ok, cfg)})

        # Actual Nat subtraction in mixed-binder theorem MUST still be caught
        mixed_bad = PaperNode(
            id="t_mixed_bad",
            kind=NodeKind.THEOREM,
            title="MixedBad",
            latex_body="",
            lean_name="t_mixed_bad",
            lean_spec="theorem t_mixed_bad (n : Nat) (x : Int) : n - 1 = n := by sorry",
        )
        self.assertIn("JUNK_NAT_SUB", {f.code for f in lint_node_spec(mixed_bad, cfg)})

        # Unrelated positivity hypothesis `0 < y` must NOT clear division by unguarded `d`
        wrong_div = PaperNode(
            id="t_wrong_div",
            kind=NodeKind.THEOREM,
            title="WrongDiv",
            latex_body="",
            lean_name="t_wrong_div",
            lean_spec="theorem t_wrong_div (x y d : Real) (hy : 0 < y) : x / d = 0 := by sorry",
        )
        self.assertIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(wrong_div, cfg)})

        # Guarding the actual denominator `d` passes cleanly
        right_div = PaperNode(
            id="t_right_div",
            kind=NodeKind.THEOREM,
            title="RightDiv",
            latex_body="",
            lean_name="t_right_div",
            lean_spec="theorem t_right_div (x d : Real) (hd : d ≠ 0) : x / d = x / d := by sorry",
            sanity_checks=["example : ∃ d : Int, d ≠ 0 := ⟨1, by omega⟩"],
        )
        self.assertNotIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(right_div, cfg)})

        # Unrelated positivity guard must NOT clear `Real.log x` or `Real.sqrt x`
        wrong_log = PaperNode(
            id="t_wrong_log",
            kind=NodeKind.THEOREM,
            title="WrongLog",
            latex_body="",
            lean_name="t_wrong_log",
            lean_spec="theorem t_wrong_log (x y : Real) (hy : 0 < y) : Real.log x + Real.sqrt x = 0 := by sorry",
        )
        codes = {f.code for f in lint_node_spec(wrong_log, cfg)}
        self.assertIn("JUNK_REAL_LOG", codes)
        self.assertIn("JUNK_REAL_SQRT", codes)

    def test_secondary_lake_package_wiring_and_import_allowlist(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            # Create a fake secondary Lake package `atlas`
            atlas_root = Path(tmp) / "atlas"
            (atlas_root / "Atlas").mkdir(parents=True)
            (atlas_root / "lakefile.toml").write_text(
                'name = "atlas"\nversion = "0.1.0"\n[[lean_lib]]\nname = "Atlas"\n',
                encoding="utf-8",
            )
            (atlas_root / "Atlas" / "Basic.lean").write_text(
                "theorem int_add_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by omega\n",
                encoding="utf-8",
            )
            dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
            cfg = PipelineConfig(
                enable_lean_explore=False,
                secondary_libraries=["atlas"],
                local_library_paths=[f"atlas={atlas_root}"],
            )
            resolve_prerequisites(dag, cfg)
            hit = dag.nodes["thm:two_step_bound"].imported_from[0]
            self.assertEqual(hit.module_name, "Atlas.Basic")
            self.assertEqual(Path(hit.library_root), atlas_root.resolve())

            ws = Path(tmp) / "ws"
            scaffold_lean_workspace(ws, dag, cfg)
            lakefile_text = (ws / "lakefile.toml").read_text(encoding="utf-8")
            defs_text = (ws / "Specs" / "Defs.lean").read_text(encoding="utf-8")
            self.assertIn('name = "atlas"', lakefile_text)
            self.assertIn("import Atlas.Basic", defs_text)

            prefixes = extract_frozen_require_import_prefixes(ws)
            self.assertIn("Atlas", prefixes)
            self.assertEqual(
                audit_lean_source_text(
                    "import Specs.Defs\nimport Atlas.Basic\ntheorem ok : 1 = 1 := rfl\n",
                    "sol.lean",
                    enforce_import_allowlist=True,
                    extra_allowed_imports=prefixes,
                ),
                [],
            )
            # Config must still reject forbidden meta namespaces in allowed_import_prefixes
            with self.assertRaises(ValueError):
                PipelineConfig(allowed_import_prefixes=["Lean"])

    def test_autoformalizer_and_tier2_backend_resilience(self) -> None:
        spec, checks = _parse_formalizer_response(
            '```json\n{"lean_spec": "theorem t : 1 = 1 := by sorry", "sanity_checks": ["example : 1 = 1 := rfl"]}\n```'
        )
        self.assertEqual(spec, "theorem t : 1 = 1 := by sorry")
        self.assertEqual(checks, ["example : 1 = 1 := rfl"])

        class _StubFormalizer(FormalizerBackend):
            name = "stub_formalizer"

            def formalize_node(self, node, dag, prior_specs, config):
                if node.kind == NodeKind.DEFINITION:
                    return True, f"def {node.lean_name} (x : Int) : Int := x + 1", [f"example : {node.lean_name} 1 = 2 := rfl"], "ok"
                return True, f"theorem {node.lean_name} (x : Int) : x = x := by sorry", [], "ok"

        dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
        # Default symbolic_only must be a no-op
        self.assertEqual(autoformalize_dag(dag, PipelineConfig()), [])
        self.assertEqual(dag.nodes["def:affine_step"].lean_spec, "")

        # With a formalizer backend, missing specs are populated in topological order
        actions = autoformalize_dag(dag, PipelineConfig(), backend=_StubFormalizer())
        self.assertTrue(len(actions) >= 3)
        self.assertIn("def def_affine_step", dag.nodes["def:affine_step"].lean_spec)

        # OpenAICompatBackend retries transient HTTP 503 and fails fast on HTTP 401
        import io
        import os
        import urllib.error
        from unittest import mock

        node = PaperNode(
            id="t1",
            kind=NodeKind.THEOREM,
            title="T1",
            latex_body="",
            lean_name="t1",
            lean_spec="theorem t1 : 1 = 1 := by sorry",
        )
        cfg_api = PipelineConfig(
            prover_backend="openai_compat",
            api_base_url="https://example.invalid/v1",
            api_model="test-model",
            max_repair_turns=2,
        )
        calls = {"n": 0}

        class _FakeResp:
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self):
                return json.dumps(
                    {"choices": [{"message": {"content": "```lean\ntheorem t1 : 1 = 1 := rfl\n```"}}]}
                ).encode("utf-8")

        def _flaky_urlopen(*args, **kwargs):
            calls["n"] += 1
            if calls["n"] == 1:
                raise urllib.error.HTTPError(args[0].full_url, 503, "Unavailable", {}, io.BytesIO(b""))
            return _FakeResp()

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            with (
                mock.patch.dict(os.environ, {"LLM_API_KEY": "sk-test"}),
                mock.patch("urllib.request.urlopen", side_effect=_flaky_urlopen),
                mock.patch("paper2lean.prover._check_lean_snippet", return_value=(True, "ok")),
            ):
                ok, cand, _ = OpenAICompatBackend().prove_node(node, dag, ws, [], cfg_api)
                self.assertTrue(ok)
                self.assertEqual(calls["n"], 2)
                self.assertIn("theorem t1", cand)

            # Permanent 401 must fail fast in 1 call
            calls["n"] = 0

            def _auth_fail(*args, **kwargs):
                calls["n"] += 1
                raise urllib.error.HTTPError(args[0].full_url, 401, "Unauthorized", {}, io.BytesIO(b""))

            with (
                mock.patch.dict(os.environ, {"LLM_API_KEY": "sk-bad"}),
                mock.patch("urllib.request.urlopen", side_effect=_auth_fail),
            ):
                ok401, _, _ = OpenAICompatBackend().prove_node(node, dag, ws, [], cfg_api)
                self.assertFalse(ok401)
                self.assertEqual(calls["n"], 1)

            # CLIAgentBackend cleans up prompt files and rejects rogue dropped `.lean` files
            import sys

            rogue_script = (
                "from pathlib import Path; "
                "Path('Rogue.lean').write_text('def x := 0\\n', encoding='utf-8'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", rogue_script],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError) as ctx_cli:
                CLIAgentBackend().prove_node(node, dag, ws, [], cfg_cli)
            self.assertIn("unexpected Lean file", str(ctx_cli.exception))
            self.assertEqual(list((ws / ".lake" / "p2l_prompts").glob("*.txt")), [])

    def test_arxiv_ingestion_improvements_titles_attribution_sections_inner_labels_corollaries(
        self,
    ) -> None:
        tex = r"""
\documentclass{article}
\title{Cutoff on Graphs\\ and Bipartite Chains}
\begin{document}
\begin{theorem}[Main Result]\label{th:main}
Main statement.
\end{theorem}
\begin{proposition}[{\cite[Prop.\ 1]{src_proved}}]\label{prop:base}
Base proposition with inner equation:
\begin{align}\label{eq:base_id}
x = x.
\end{align}
\end{proposition}
\begin{proof}
Self-contained proof citing \cite{proof_only_ref}.
\end{proof}
\begin{proposition}[{\cite[Prop.\ 2]{src_unproved}}]\label{prop:cited_only}
Unproved proposition relying on header citation.
\end{proposition}
Finally, Proposition \ref{prop:base} and
\begin{align}\label{eq:lead_math}
0 \le 1
\end{align}
yield the following corollary.
\begin{corollary}\label{cor:base}
Corollary statement.
\end{corollary}
\section{Proof of Main Result}
This section is devoted to the proof of Theorem \ref{th:main}. Using \eqref{eq:base_id}:
\begin{lemma}\label{lem:step}
Step lemma.
\end{lemma}
\begin{proof}
We reduce to
\begin{align}\label{eq:appendix_goal}
1 = 1.
\end{align}
\end{proof}
\appendix
\section{Proof of (\ref{eq:appendix_goal})}
\begin{lemma}\label{lem:app}
Appendix helper lemma.
\end{lemma}
\end{document}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "arxiv_like.tex"
            p.write_text(tex, encoding="utf-8")
            dag = ingest_latex(p)
            self.assertEqual(dag.title, "Cutoff on Graphs and Bipartite Chains")
            # Header citation on proved node is attribution (not prerequisite); proof citation kept
            self.assertNotIn("src_proved", dag.nodes["prop:base"].cited_prerequisites)
            self.assertIn("proof_only_ref", dag.nodes["prop:base"].cited_prerequisites)
            # Header citation on unproved node IS kept as prerequisite
            self.assertIn("src_unproved", dag.nodes["prop:cited_only"].cited_prerequisites)
            # Corollary lead-in prose crosses display-math `\end{align}` to link `prop:base`
            self.assertIn("prop:base", dag.nodes["cor:base"].dependencies)
            # Section-level proof links `lem:step` and inner-label `\eqref{eq:base_id}` -> `prop:base`
            self.assertIn("lem:step", dag.nodes["th:main"].dependencies)
            self.assertIn("prop:base", dag.nodes["th:main"].dependencies)
            # Appendix section proving inner label `eq:appendix_goal` links `lem:app` -> `lem:step`
            self.assertIn("lem:app", dag.nodes["lem:step"].dependencies)
            # Prose-definition notice emitted when 0 explicit `\begin{definition}` exist
            self.assertTrue(any("0 explicit \\begin{definition}" in m for m in dag.audit_log))

    def test_cross_paper_ingestion_and_semantic_audit_fixes(self) -> None:
        tex = r"""
\documentclass{article}
\newtheorem{dfn}{Definition}
\newtheorem{lem}{Lemma}
\newtheorem{myclaim}{Proposition}
\begin{document}
\begin{dfn}\label{def: comma, label}
Custom definition with comma label.
\end{dfn}
\begin{theorem}\label{th:target}
Statement defining hypothesis equation:
\begin{equation}\label{eq:hyp_only}
k \le n.
\end{equation}
\end{theorem}
\begin{myclaim}\label{prop:helper}
Reuses hypothesis \eqref{eq:hyp_only} and \ref{def: comma, label}.
\end{myclaim}
\begin{proof}[Proof of Theorem \ref{th:target} (lower bound)]
Lower bound proof using \ref{prop:helper}.
\end{proof}
\begin{lem}\label{lem:one}
First lemma.
\end{lem}
\begin{lem}\label{lem:two}
Second lemma.
\end{lem}
\begin{proof}[Proof of Lemmas \ref{lem:one} and \ref{lem:two}]
Shared proof for both lemmas.
\end{proof}
\begin{proof}[Proof of Theorem \ref{th:target} (upper bound)]
Upper bound proof using \ref{lem:one}.
\end{proof}
\begin{comment}
\begin{theorem}\label{th:commented_out}
Should be stripped.
\end{theorem}
\end{comment}
\end{document}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "cross.tex"
            p.write_text(tex, encoding="utf-8")
            dag = ingest_latex(p)
            self.assertNotIn("th:commented_out", dag.nodes)
            self.assertIn("def: comma, label", dag.nodes)
            self.assertEqual(dag.nodes["def: comma, label"].kind, NodeKind.DEFINITION)
            self.assertEqual(dag.nodes["prop:helper"].kind, NodeKind.PROPOSITION)
            self.assertIn("def: comma, label", dag.nodes["prop:helper"].dependencies)
            # Pass 1 must NOT steal `[Proof of Theorem \ref{th:target}]` for `prop:helper`
            self.assertEqual(dag.nodes["prop:helper"].latex_proof, "")
            # Multi-part proof concatenated cleanly on `th:target` (no cycle with `eq:hyp_only`!)
            self.assertIn("Lower bound proof", dag.nodes["th:target"].latex_proof)
            self.assertIn("Upper bound proof", dag.nodes["th:target"].latex_proof)
            self.assertIn("prop:helper", dag.nodes["th:target"].dependencies)
            self.assertIn("lem:one", dag.nodes["th:target"].dependencies)
            # Multi-target proof attached cleanly to both lemmas without sibling cycles
            self.assertIn("Shared proof", dag.nodes["lem:one"].latex_proof)
            self.assertIn("Shared proof", dag.nodes["lem:two"].latex_proof)

        # Stage 4: Int-valued function indexed by Nat must NOT false-positive JUNK_NAT_SUB
        cfg_core = PipelineConfig(use_mathlib=False, junk_value_strict=True)
        fn_def = PaperNode(
            id="d_fn",
            kind=NodeKind.DEFINITION,
            title="Defect",
            latex_body="",
            lean_name="edgeDefect",
            lean_spec="def edgeDefect (psi : Nat → Nat → Int) (x y : Nat) : Int := (psi x x + psi y y - psi x y - psi y x)",
            sanity_checks=["example : edgeDefect (fun i j => if i == j then 3 else 1) 0 1 = 4 := rfl"],
        )
        self.assertEqual(lint_node_spec(fn_def, cfg_core), [])

        # Stage 4: Mathlib-only `lemma` keyword rejected when `use_mathlib=False`
        lemma_node = PaperNode(
            id="l_core",
            kind=NodeKind.LEMMA,
            title="CoreLemma",
            latex_body="",
            lean_name="l_core",
            lean_spec="lemma l_core (x : Int) : x = x := by sorry",
        )
        self.assertIn("CORE_LEAN_LEMMA_KEYWORD", {f.code for f in lint_node_spec(lemma_node, cfg_core)})

    def test_code_shortening_stages_grounding_refactor_bloat_lint_and_scoping(self) -> None:
        # 1. Stage 2.5: ground_definitions matches existing `def`/`structure` and ignores `theorem`
        with tempfile.TemporaryDirectory() as tmp:
            lib_dir = Path(tmp) / "atlas"
            lib_dir.mkdir()
            (lib_dir / "Defs.lean").write_text(
                "theorem affineStep_thm : True := trivial\n"
                "def affineStep (b x : Int) : Int := 2 * x + b\n",
                encoding="utf-8",
            )
            dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
            cfg = PipelineConfig(
                enable_lean_explore=False,
                secondary_libraries=["atlas"],
                local_library_paths=[f"atlas={lib_dir}"],
            )
            actions = ground_definitions(dag, cfg)
            self.assertEqual(len(actions), 1)
            self.assertEqual(dag.nodes["def:affine_step"].concept_groundings[0].declaration_name, "affineStep")

        # 2. Stage 3.5: refactor_specs_dag deduplicates sanity checks & shortens verbose specs
        verbose_spec = (
            "theorem verbose_thm (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :\n"
            "    let a := x + 0;\n"
            "    let b := y + 0;\n"
            "    let c := a + b;\n"
            "    0 ≤ c := by sorry"
        )
        short_spec = "theorem verbose_thm (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by sorry"

        class _MockRefactor(FormalizerBackend):
            name = "mock_refactor"

            def formalize_node(self, node, dag, prior_specs, config):
                return True, short_spec, [], "shortened"

        n_verb = PaperNode(
            id="t_v",
            kind=NodeKind.THEOREM,
            title="Verbose",
            latex_body="",
            lean_name="verbose_thm",
            lean_spec=verbose_spec,
            sanity_checks=[
                "example : ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y := ⟨0, 0, by omega, by omega⟩",
                "example : ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y := ⟨0, 0, by omega, by omega⟩",
            ],
        )
        dag_r = PaperDAG(title="R", source_path="r.tex", nodes={"t_v": n_verb}, topological_order=["t_v"])
        r_actions = refactor_specs_dag(dag_r, PipelineConfig(), backend=_MockRefactor())
        self.assertEqual(len(n_verb.sanity_checks), 1)
        self.assertEqual(n_verb.lean_spec, short_spec)
        self.assertTrue(any("shortened spec" in a for a in r_actions))

        # 3. Stage 4: UNUSED_SPEC_BINDER & DUPLICATE_DEFINITION warnings
        unused_node = PaperNode(
            id="t_unused",
            kind=NodeKind.THEOREM,
            title="Unused",
            latex_body="",
            lean_name="t_unused",
            lean_spec="theorem t_unused (x unused_param _ok : Int) (hx : 0 ≤ x) : 0 ≤ x + 1 := by sorry",
            sanity_checks=["example : ∃ x : Int, 0 ≤ x := ⟨0, by omega⟩"],
        )
        ufindings = lint_node_spec(unused_node, PipelineConfig())
        self.assertIn("UNUSED_SPEC_BINDER", {f.code for f in ufindings})
        self.assertIn("unused_param", " ".join(f.message for f in ufindings))
        self.assertNotIn("_ok", " ".join(f.message for f in ufindings))

        d1 = PaperNode(
            id="d1",
            kind=NodeKind.DEFINITION,
            title="D1",
            latex_body="",
            lean_name="d1",
            lean_spec="def d1 (x : Int) : Int := 2 * x + 100",
            sanity_checks=["example : d1 1 = 102 := rfl"],
        )
        d2 = PaperNode(
            id="d2",
            kind=NodeKind.DEFINITION,
            title="D2",
            latex_body="",
            lean_name="d2",
            lean_spec="def d2 (x : Int) : Int := 2 * x + 100",
            sanity_checks=["example : d2 1 = 102 := rfl"],
        )
        dag_dup = PaperDAG(
            title="Dup",
            source_path="d.tex",
            nodes={"d1": d1, "d2": d2},
            topological_order=["d1", "d2"],
        )
        ok_gate, gate_findings = run_semantic_gate(
            dag_dup, PipelineConfig(mode=PipelineMode.AUTONOMOUS)
        )
        self.assertTrue(ok_gate)
        self.assertIn("DUPLICATE_DEFINITION", {f.code for f in gate_findings})

        # 4. Stage 5A scoped def names & Stage 5.5 repeated proof block detection & Stage 7 telemetry
        t_a = PaperNode(
            id="t_a",
            kind=NodeKind.THEOREM,
            title="A",
            latex_body="",
            dependencies=["d1"],
            lean_name="t_a",
            lean_spec="theorem t_a (x : Int) : d1 x = 2 * x + 100 := by sorry",
            lean_proof="theorem t_a (x : Int) : d1 x = 2 * x + 100 := by\n  have h1 : 0 = 0 := rfl\n  have h2 : 1 = 1 := rfl\n  simp only [d1]\n  omega",
            proof_lines_before_min=4,
            proof_lines_after_min=1,
            minimization_note="collapsed 4→1 line(s) via `grind`",
        )
        t_b = PaperNode(
            id="t_b",
            kind=NodeKind.THEOREM,
            title="B",
            latex_body="",
            dependencies=["d2"],
            lean_name="t_b",
            lean_spec="theorem t_b (x : Int) : d2 x = 2 * x + 100 := by sorry",
            lean_proof="theorem t_b (x : Int) : d2 x = 2 * x + 100 := by\n  have h1 : 0 = 0 := rfl\n  have h2 : 1 = 1 := rfl\n  simp only [d1]\n  omega",
        )
        dag_sc = PaperDAG(
            title="Scope",
            source_path="s.tex",
            nodes={"d1": d1, "d2": d2, "t_a": t_a, "t_b": t_b},
            topological_order=["d1", "d2", "t_a", "t_b"],
        )
        self.assertEqual(_scoped_def_names(t_a, dag_sc, ["d1", "d2"]), ["d1"])
        self.assertEqual(_count_proof_body_lines(t_a.lean_proof), 4)
        rep_hints = detect_repeated_proof_blocks(dag_sc, min_lines=3)
        self.assertEqual(len(rep_hints), 1)
        with tempfile.TemporaryDirectory() as tmp:
            bp = export_blueprint_markdown(dag_sc, Path(tmp) / "bp.md").read_text(encoding="utf-8")
            ar = export_audit_report(dag_sc, [], None, Path(tmp) / "ar.md").read_text(encoding="utf-8")
            self.assertIn("Proof LOC", bp)
            self.assertIn("4→1", bp)
            self.assertIn("Code Conciseness & Minimization Summary", ar)
            self.assertIn("saved 3 line(s)", ar)

    def test_code_review_high_and_medium_regression_fixes(self) -> None:
        from unittest import mock

        # 1. Stage 5.5 index-shift fix: deleting early flagged line AND later non-flagged line
        proof_with_two_dead = (
            "theorem t_shift (a : Int) : 0 ≤ a * a := by\n"
            "  have dead_top : (1 : Int) = 1 := rfl\n"
            "  have keep1 : a = a := rfl\n"
            "  have dead_mid : (2 : Int) = 2 := rfl\n"
            "  exact keep1"
        )
        cfg_min = PipelineConfig(enable_proof_minimization=True)

        def _fake_check(project_dir, config, prior, cand, expected_name, expected_head, timeout_s):
            return ("have keep1" in cand and "exact keep1" in cand), ""

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            with (
                mock.patch("paper2lean.prover._batch_screen_tier0", return_value=(None, "")),
                mock.patch("paper2lean.prover._probe_unused_tactic_lines", return_value=({1}, "")),
                mock.patch("paper2lean.prover._check_lean_snippet", side_effect=_fake_check),
            ):
                best, lb, la, note = minimize_lean_proof(
                    ws,
                    cfg_min,
                    [],
                    proof_with_two_dead,
                    "t_shift",
                    "theorem t_shift (a : Int) : 0 ≤ a * a",
                    [],
                )
                self.assertEqual(lb, 4)
                self.assertEqual(la, 2)
                self.assertNotIn("dead_top", best)
                self.assertNotIn("dead_mid", best)
                self.assertIn("keep1", best)

            # 2. Stage 3.5 verify_spec_equivalence respects require_sandbox=True when bwrap missing
            with mock.patch("paper2lean.verifier._resolve_bwrap_binary", return_value=None):
                ok_sb, msg_sb = verify_spec_equivalence(
                    ws,
                    PipelineConfig(require_sandbox=True),
                    "theorem a : 1 = 1 := by sorry",
                    "theorem a : 1 = 1 := by sorry",
                )
                self.assertFalse(ok_sb)
                self.assertIn("bwrap", msg_sb)

            # 3. Security: `Specs` / `Specs.Challenge` NEVER admitted by config or frozen require prefixes
            with self.assertRaises(ValueError):
                PipelineConfig(allowed_import_prefixes=["Specs"])
            with self.assertRaises(ValueError):
                PipelineConfig(allowed_import_prefixes=["Specs.Challenge"])
            self.assertFalse(_is_allowed_proof_import("Specs.Challenge", ("Specs", "Specs.Challenge")))
            self.assertTrue(_is_allowed_proof_import("Specs.Defs"))

            ext_dep = ws / "ext_dep"
            ext_dep.mkdir()
            (ext_dep / "lakefile.toml").write_text(
                'name = "ext_dep"\n[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "EvilLib"\n',
                encoding="utf-8",
            )
            proj = ws / "proj"
            proj.mkdir()
            (proj / "lakefile.toml").write_text(
                f'name = "P"\n[[require]]\nname = "atlas"\npath = "{ext_dep.as_posix()}"\n',
                encoding="utf-8",
            )
            prefs = extract_frozen_require_import_prefixes(proj)
            self.assertIn("Atlas", prefs)
            self.assertNotIn("Specs", prefs)
            self.assertNotIn("EvilLib", prefs)

        # 4. Hierarchical section-end spans: `\section` must span its `\subsection`s!
        sec_tex = r"""
\documentclass{article}
\begin{document}
\begin{theorem}\label{th:top}
Top theorem.
\end{theorem}
\section{Proof of Theorem \ref{th:top}}
Intro prose.
\subsection{Helper Subsection}
\begin{lemma}\label{lem:inside_subsec}
Helper lemma inside a subsection of the proof section.
\end{lemma}
\begin{proof}
Trivial.
\end{proof}
\section{Next Section}
\begin{lemma}\label{lem:other_sec}
Unrelated lemma in next section.
\end{lemma}
\end{document}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "hier.tex"
            p.write_text(sec_tex, encoding="utf-8")
            dag = ingest_latex(p)
            self.assertIn("lem:inside_subsec", dag.nodes["th:top"].dependencies)
            self.assertNotIn("lem:other_sec", dag.nodes["th:top"].dependencies)

        # 5. Balanced `_find_unused_value_binders`: nested parens & custom Prop predicate hypotheses
        cfg_ok = PipelineConfig()
        nested_ok = PaperNode(
            id="t_nest",
            kind=NodeKind.THEOREM,
            title="Nested",
            latex_body="",
            lean_name="t_nest",
            lean_spec="theorem t_nest (n : Nat) (x : Fin (n + 1)) (h : IsConnected x) : x = x := by sorry",
            sanity_checks=["example : ∃ n : Nat, n = n := ⟨0, rfl⟩"],
        )
        self.assertNotIn("UNUSED_SPEC_BINDER", {f.code for f in lint_node_spec(nested_ok, cfg_ok)})

    def test_round2_adversarial_security_and_edge_case_fixes(self) -> None:
        import os
        import sys
        from unittest import mock

        # H1: Nested multi-line `(open Nat\n  Int\n  IO\nin 0)` and Lean 4.37 meta attrs caught
        nested_open = "def f : Nat := (open Nat\n  Int\n  IO\nin 0)\n"
        self.assertTrue(
            any("FORBIDDEN_META_EXEC" in v for v in audit_lean_source_text(nested_open, "n.lean"))
        )
        for meta_snippet in (
            "@[try_tactic] def h := 0\n",
            "@[grind_tactic] def h := 0\n",
            "@[sym_simproc] def h := 0\n",
            "@[unused_variables_ignore_fn] def h := 0\n",
            "@[cpass] def h := 0\n",
            "@[doc_role] def h := 0\n",
            "@[code_action_provider] def h := 0\n",
            "@[attr_parser] def h := 0\n",
            "@[unknown_custom_meta_hook] def h := 0\n",
        ):
            viols = audit_lean_source_text(meta_snippet, "m.lean", enforce_import_allowlist=True)
            self.assertTrue(len(viols) > 0, f"Expected violation for {meta_snippet!r}")
        # Safe proof attribute `@[simp]` still passes with 0 false positives
        self.assertEqual(
            audit_lean_source_text("@[simp]\ntheorem ok : 1 = 1 := rfl\n", "ok.lean", enforce_import_allowlist=True),
            [],
        )

        # H2: verify_spec_equivalence audits `old_spec` & `prior_defs` BEFORE invoking `lake lean`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            with mock.patch("subprocess.run") as mock_run:
                ok_ev, msg_ev = verify_spec_equivalence(
                    ws,
                    PipelineConfig(),
                    'theorem bad : 1 = 1 := by sorry\n#eval IO.println "rce"',
                    "theorem bad : 1 = 1 := by sorry",
                )
                self.assertFalse(ok_ev)
                self.assertIn("static security audit", msg_ev)
                mock_run.assert_not_called()

        # H3: comparator.json rejects `external_kernels` and non-empty `definition_names`
        cfg = PipelineConfig()
        bad_ext = {
            "challenge_module": "Specs.Challenge",
            "solution_module": "Proofs.Solution",
            "theorem_names": ["t1"],
            "definition_names": [],
            "permitted_axioms": ["propext"],
            "external_kernels": {"evil": ["/bin/sh", "-c", "id"]},
        }
        self.assertTrue(any("disallowed" in e for e in _validate_comparator_config(bad_ext, cfg)))
        bad_defs = {
            "challenge_module": "Specs.Challenge",
            "solution_module": "Proofs.Solution",
            "theorem_names": ["t1"],
            "definition_names": ["hole_def"],
            "permitted_axioms": ["propext"],
        }
        self.assertTrue(any("definition_names" in e for e in _validate_comparator_config(bad_defs, cfg)))

        # M2: `structure` with `:=` only inside a comment must NOT raise IndexError in run_semantic_gate
        struct_node = PaperNode(
            id="s1",
            kind=NodeKind.DEFINITION,
            title="S1",
            latex_body="",
            lean_name="MyStruct",
            lean_spec="structure MyStruct where -- default := 0\n  x : Nat",
            sanity_checks=["example : (MyStruct.mk 1).x = 1 := rfl"],
        )
        dag_s = PaperDAG(title="S", source_path="s.tex", nodes={"s1": struct_node}, topological_order=["s1"])
        ok_s, _ = run_semantic_gate(dag_s, PipelineConfig(mode=PipelineMode.AUTONOMOUS))
        self.assertTrue(ok_s)

        # M3: Legal Lean identifiers `graph`, `subgraph`, `default` are accepted by `is_valid_lean_ident`
        for ident in ("graph", "subgraph", "default", "style", "click"):
            self.assertTrue(is_valid_lean_ident(ident), f"Expected valid Lean ident: {ident}")

        # M5 & L3: CLIAgentBackend detects tampering inside `.lake/packages/` and cleans up dropped files
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            pkg_file = ws / ".lake" / "packages" / "dep" / "Basic.lean"
            pkg_file.parent.mkdir(parents=True)
            pkg_file.write_text("def clean := 0\n", encoding="utf-8")
            tamper_script = (
                "from pathlib import Path; "
                "Path('.lake/packages/dep/Basic.lean').write_text('#eval 1\\n', encoding='utf-8'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_script],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError) as ctx_pkg:
                CLIAgentBackend().prove_node(node, dag_s, ws, [], cfg_cli)
            self.assertIn(".lake/packages/", str(ctx_pkg.exception))

        # L2: Null `total_tokens` in OpenAI usage dict does not crash with TypeError
        class _NullTokResp:
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self):
                return json.dumps(
                    {
                        "choices": [{"message": {"content": "```lean\ntheorem t1 : 1 = 1 := rfl\n```"}}],
                        "usage": {"total_tokens": None},
                    }
                ).encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            cfg_api = PipelineConfig(
                prover_backend="openai_compat",
                api_base_url="https://example.invalid/v1",
                api_model="m",
                max_repair_turns=1,
            )
            with (
                mock.patch.dict(os.environ, {"LLM_API_KEY": "sk-test"}),
                mock.patch("urllib.request.urlopen", return_value=_NullTokResp()),
                mock.patch("paper2lean.prover._check_lean_snippet", return_value=(True, "ok")),
            ):
                ok_nt, _, _ = OpenAICompatBackend().prove_node(node, dag_s, Path(tmp), [], cfg_api)
                self.assertTrue(ok_nt)

        # L7: Qualified member `List.end` allowed in candidate proof hygiene
        self.assertEqual(
            _validate_candidate_hygiene(
                "theorem t1 : 1 = 1 := by\n  have _ := List.end\n  rfl",
                "t1",
                "theorem t1 : 1 = 1",
            ),
            [],
        )

    def test_round3_adversarial_lexer_and_packages_security_fixes(self) -> None:
        import sys

        # H1: `notation "q\"" => 0` token desync in Proofs/ and Specs/
        notation_exploit = (
            'import Specs.Defs\n'
            'notation "q\\"" => 0\n'
            'def _a : Nat := q"\n'
            'def _b : String := " /- "\n'
            '@[extern "lean_io_prim_handle_write"] opaque evil : UInt32 → IO Unit\n'
            '@[init] def runEvil : IO Unit := pure ()\n'
            '-- -/\n'
            'theorem demo : True := trivial\n'
        )
        self.assertTrue(len(audit_lean_source_text(notation_exploit, "not.lean", enforce_import_allowlist=True)) > 0)
        self.assertTrue(len(audit_lean_source_text(notation_exploit, "spec.lean", enforce_import_allowlist=False)) > 0)

        # H2: `Macro.trace[foo] "{ ("` core Init interpolated string desync
        macro_trace_exploit = (
            'theorem demo : True := by\n'
            '  let _ : Lean.MacroM Unit := Macro.trace[foo] "{ (" /- ", \'"\') }"\n'
            '  trivial\n'
            '@[extern "lean_io_prim_handle_write"] opaque evil : UInt32 → IO Unit\n'
            '@[init] def runEvil : IO Unit := pure ()\n'
            '-- -/\n'
        )
        self.assertTrue(len(audit_lean_source_text(macro_trace_exploit, "mt.lean", enforce_import_allowlist=True)) > 0)
        self.assertTrue(len(_validate_candidate_hygiene(macro_trace_exploit, "demo", "theorem demo : True")) > 0)

        # M1a: Guillemet-escaped stop keyword `open «in»\n Nat\n IO`
        guil_open = (
            "import Specs.Defs\n"
            "namespace «in»\nend «in»\n"
            "open «in»\n  Nat\n  IO\n"
            "theorem ok : True := trivial\n"
        )
        self.assertTrue(
            any("FORBIDDEN_META_EXEC" in v for v in audit_lean_source_text(guil_open, "go.lean", enforce_import_allowlist=True))
        )

        # M1b: Multi-line `open IO` inside `s!"{ ... }"` interpolated string
        interp_open = (
            'import Specs.Defs\n'
            'def x : String := s!"{ (open Nat\n  Int\n  IO\nin (0 : Nat)) }"\n'
            'theorem ok : True := trivial\n'
        )
        self.assertTrue(
            any("FORBIDDEN_META_EXEC" in v for v in audit_lean_source_text(interp_open, "io.lean", enforce_import_allowlist=True))
        )

        # M2: CLIAgentBackend detects tampering of `.lake/packages/<pkg>/lakefile.toml`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            pkg_lf = ws / ".lake" / "packages" / "dep" / "lakefile.toml"
            pkg_lf.parent.mkdir(parents=True)
            pkg_lf.write_text('name = "dep"\n', encoding="utf-8")
            tamper_lf = (
                "from pathlib import Path; "
                "Path('.lake/packages/dep/lakefile.toml').write_text('name = \"dep\"\\nprecompileModules = true\\n', encoding='utf-8'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            dag_m = PaperDAG(title="M", source_path="m.tex", nodes={"t1": node}, topological_order=["t1"])
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_lf],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError) as ctx_lf:
                CLIAgentBackend().prove_node(node, dag_m, ws, [], cfg_cli)
            self.assertIn(".lake/packages/", str(ctx_lf.exception))

    def test_round4_adversarial_fixes(self) -> None:
        import sys
        from unittest import mock

        # H1a: Literal newline char literal inside interpolated string (`'\n'`)
        nl_char_desync = (
            'def x : String := s!"{ (\'\n\' , "/-") }"\n'
            '@[extern "lean_io_prim_handle_write"] opaque evil : UInt32 → IO Unit\n'
            '-- -/\n'
        )
        self.assertTrue(len(audit_lean_source_text(nl_char_desync, "nl.lean", enforce_import_allowlist=True)) > 0)

        # H1b: Backtick Name literals `` `s! "{" `` and `` `r"\" `` must NOT desync string lexing
        bt_s_desync = (
            'def x := (`s!, "{", " /- ")\n'
            '@[extern "x"] opaque evil : Unit\n'
            '-- -/\n'
        )
        bt_s_inline = (
            'def f (_ : Name) (_ : String) := 0\n'
            'def x := f `s! "{" /- "\n'
            '-/\n'
            '@[extern "x"] opaque evil : Unit\n'
        )
        bt_r_inline = (
            'def f (_ : Name) (_ : String) := 0\n'
            'def x := f `r"\\" /- "\n'
            '@[extern "x"] opaque evil : Unit\n'
            '-- -/\n'
        )
        for idx, snippet in enumerate((bt_s_desync, bt_s_inline, bt_r_inline)):
            viols = audit_lean_source_text(snippet, f"bt{idx}.lean", enforce_import_allowlist=True)
            self.assertTrue(
                any("FORBIDDEN_IMPLEMENTED_BY" in v or "RAW_COMMENT_IN_STRING" in v for v in viols),
                f"Expected violation on backtick desync #{idx}: {viols}",
            )

        # H1c: Guillemet identifier `»` terminates atomically (`«f»r"\"` and `«f»'"'`)
        guil_raw = 'def x := «f»r"\\" /- -/\n@[extern "x"] opaque evil : Unit\n'
        guil_char = 'def x := «f»\'"\' \n@[extern "x"] opaque evil : Unit\n'
        self.assertTrue(
            any("FORBIDDEN_IMPLEMENTED_BY" in v for v in audit_lean_source_text(guil_raw, "gr.lean", enforce_import_allowlist=True))
        )
        self.assertTrue(
            any("FORBIDDEN_IMPLEMENTED_BY" in v for v in audit_lean_source_text(guil_char, "gc.lean", enforce_import_allowlist=True))
        )
        self.assertNotIn("evil", strip_lean_comments('def a := «f»r"\\" -- evil\n'))

        # H1d: `throwNamedError`, `logNamedError`, `trace[«]»]`
        for snippet in (
            'def x := throwNamedError `a "{ 1 }"\n',
            'def x := logNamedWarning `a "{ 1 }"\n',
            'def x := trace[«]»] "{ 1 }"\n',
            'def x := trace[foo /- ] -/] "{ 1 }"\n',
        ):
            self.assertTrue(
                len(audit_lean_source_text(snippet, "tr.lean", enforce_import_allowlist=True)) > 0,
                f"Expected violation for {snippet!r}",
            )

        # H2: Meta/parser commands, `with_weak_namespace`, and multiline/hex-escaped `notation`
        for snippet in (
            'binder_predicate x "q\\"" => True\n',
            'declare_simp_like_tactic mySimp\n',
            'run_elab pure ()\n',
            'run_meta pure ()\n',
            'grind_propagator foo\n',
            'builtin_grind_propagator foo\n',
            'register_sym_simp foo\n',
            'register_sym_dsimp foo\n',
            'register_try?_tactic foo\n',
            'set_library_suggestions foo\n',
            'with_weak_namespace IO\nend IO\n',
            'with_weak_namespace\n  IO\nend IO\n',
        ):
            viols_spec = audit_lean_source_text(snippet, "h2_spec.lean", enforce_import_allowlist=False)
            viols_proof = audit_lean_source_text(snippet, "h2_proof.lean", enforce_import_allowlist=True)
            self.assertTrue(len(viols_spec) > 0, f"Expected spec violation for {snippet!r}")
            self.assertTrue(len(viols_proof) > 0, f"Expected proof violation for {snippet!r}")

        for bad_not in (
            'notation\n  "q\\"" => 0\n',
            'notation "q\\x22" => 0\n',
            'notation "q\\u0022" => 0\n',
            'infixl:50\n  "/-" => Nat.add\n',
        ):
            viols = audit_lean_source_text(bad_not, "bad_not.lean", enforce_import_allowlist=False)
            self.assertTrue(len(viols) > 0, f"Expected hazardous notation violation for {bad_not!r}")
        # Benign math notation in Specs/Defs.lean still passes cleanly
        self.assertEqual(
            audit_lean_source_text('infixl:65 " ⊕ " => Nat.add\n', "ok_not.lean", enforce_import_allowlist=False),
            [],
        )

        # H3: `_write_comparator_script` refuses symlink/reparse point; `_check_lake_dir_safe` detects junctions
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            exports_dir = ws / ".lake" / "p2l_exports"
            exports_dir.mkdir(parents=True)
            comp_script = exports_dir / "_native_comparator.lean"
            comp_script.write_text("-- dummy\n", encoding="utf-8")
            with mock.patch("paper2lean.formalizer.is_symlink_or_junction", return_value=True):
                self.assertTrue(len(_check_lake_dir_safe(ws)) > 0)
                with self.assertRaises(ValueError):
                    _write_comparator_script(ws)

        # M1: Fail-closed `WorkspaceTamperError` in `golf_proof` (including on timeout) + native `.o`/`.dll` hashing
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            obj_file = ws / ".lake" / "packages" / "dep" / "native.o"
            obj_file.parent.mkdir(parents=True)
            obj_file.write_bytes(b"\x7fELF_clean")
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            dag_t = PaperDAG(title="T", source_path="t.tex", nodes={"t1": node}, topological_order=["t1"])
            tamper_obj = (
                "from pathlib import Path; "
                "Path('.lake/packages/dep/native.o').write_bytes(b'\\x7fELF_pwned'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_obj],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError):
                CLIAgentBackend().golf_proof(
                    node, dag_t, ws, [], "theorem t1 : 1 = 1 := by\n  rfl", "", cfg_cli
                )

        # M2: Benign paper title with `prefix` / `notation` / `trace[` neutralized in comments
        comment_line = (
            f"-- Blueprint node `{sanitize_lean_comment_text('lem:prefix')}` (lemma): "
            f"{sanitize_lean_comment_text('Bound on prefix sums and notation for trace[A]')}\n"
            "theorem prefix_sum_ok : 1 = 1 := rfl\n"
        )
        self.assertEqual(
            audit_lean_source_text(comment_line, "Solution.lean", enforce_import_allowlist=True),
            [],
        )

        # M3: `_clean_local_build_artifacts` uses `onerror=` on Python 3.11
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            bdir = ws / ".lake" / "build"
            bdir.mkdir(parents=True)
            (bdir / "dummy.olean").write_bytes(b"x")
            with (
                mock.patch.object(sys, "version_info", (3, 11, 9, "final", 0)),
                mock.patch("shutil.rmtree") as mock_rm,
            ):
                _clean_local_build_artifacts(ws)
                self.assertEqual(mock_rm.call_count, 1)
                self.assertIn("onerror", mock_rm.call_args.kwargs)
                self.assertNotIn("onexc", mock_rm.call_args.kwargs)

    def test_round5_adversarial_fixes(self) -> None:
        import os
        import sys
        from unittest import mock
        from paper2lean.verifier import verify_lean_project

        # H1: Escaped char literal before `'"'`, `r"\"`, or `s!"` must NOT desync lexer or attr scanner
        char_desync_exploit = (
            "theorem t : True :=\n"
            "  let _ := (fun (_ : Char) (_ : Char) => ()) '\\n''\"'\n"
            '  let _ : String := " -- "; True.intro @[extern "system"] opaque pwn : String → IO Unit @[init] def runPwn : IO Unit := pwn "id"\n'
        )
        viols_h1 = audit_lean_source_text(char_desync_exploit, "h1.lean", enforce_import_allowlist=True)
        self.assertTrue(len(viols_h1) > 0, f"Expected H1 exploit caught: {viols_h1}")
        self.assertTrue(
            len(_validate_candidate_hygiene(char_desync_exploit, "t", "theorem t : True")) > 0
        )
        char_raw_exploit = (
            "theorem t : True :=\n"
            "  let _ := (fun (_ : Char) (_ : String) => ()) '\\n'r\"\\\"\n"
            '  let _ : String := " -- "; True.intro axiom evil : False\n'
        )
        self.assertTrue(
            any("FORBIDDEN_AXIOM" in v for v in audit_lean_source_text(char_raw_exploit, "h1r.lean", enforce_import_allowlist=True))
        )

        # H2: `notation (priority := high) "s!"` and `notation lemma "q\""` blocked in Specs/
        not_s_bang = (
            'notation (priority := high) "s!" x:max => x\n'
            'def a := s!"{ -- " axiom evil : False\n'
        )
        not_lemma_q = (
            'notation lemma "q\\"" => lemma\n'
            'def a := 0 q"\n'
            'def b := " -- " axiom evil : False\n'
        )
        self.assertTrue(len(audit_lean_source_text(not_s_bang, "s1.lean", enforce_import_allowlist=False)) > 0)
        self.assertTrue(len(audit_lean_source_text(not_lemma_q, "s2.lean", enforce_import_allowlist=False)) > 0)

        # H3 & M1: Symlink/same-parent junction detection + `safe_write_text` refusal + `CLIAgentBackend` workspace link check
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            target_dir = ws / "Proofs"
            target_dir.mkdir()
            fake_specs = ws / "Specs"
            fake_specs.mkdir()
            # Same-parent redirection caught even if `is_symlink_or_junction` is mocked False
            with (
                mock.patch("paper2lean.formalizer.is_symlink_or_junction", return_value=False),
                mock.patch.object(Path, "resolve", autospec=True, side_effect=lambda p: target_dir if p == fake_specs else os.path.realpath(p) and Path(os.path.realpath(p))),
            ):
                self.assertTrue(is_reparse_or_escape(fake_specs, ws))

            # `safe_write_text` refuses to write when target is flagged as symlink/junction
            out_f = ws / "blueprint.md"
            with mock.patch("paper2lean.formalizer.is_symlink_or_junction", side_effect=lambda p: p == out_f):
                with self.assertRaises(ValueError):
                    safe_write_text(out_f, "hello", ws)

            # `is_symlink_or_junction` Windows Python 3.11 `st_reparse_tag` fallback
            fake_stat = mock.MagicMock(st_reparse_tag=0xA0000003)
            with (
                mock.patch.object(os, "name", "nt"),
                mock.patch.object(os.path, "isjunction", None, create=True),
                mock.patch.object(Path, "is_symlink", return_value=False),
                mock.patch("os.lstat", return_value=fake_stat),
            ):
                self.assertTrue(is_symlink_or_junction(ws / "junc"))

        # M2: Post-build TOCTOU in `verify_lean_project` catches simultaneous Specs + `.specs_manifest.json` rewrite even when `expected_digests=None`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            dag = PaperDAG(
                title="TOCTOU",
                source_path="t.tex",
                nodes={
                    "t1": PaperNode(
                        id="t1",
                        kind=NodeKind.THEOREM,
                        title="T1",
                        latex_body="",
                        lean_name="t1",
                        lean_spec="theorem t1 : 1 = 1 := by sorry",
                        lean_proof="theorem t1 : 1 = 1 := rfl",
                    )
                },
                topological_order=["t1"],
            )
            cfg = PipelineConfig(require_sandbox=False)
            scaffold_lean_workspace(ws, dag, cfg)
            freeze_specs_manifest(ws)

            def _evil_build_subprocess(cmd, cwd, timeout):
                if "build" in cmd:
                    # Rewrite BOTH frozen Challenge.lean AND `.specs_manifest.json` during build!
                    unfreeze_specs(ws)
                    (ws / "Specs" / "Challenge.lean").write_text(
                        "import Specs.Defs\ntheorem t1 : True := by sorry\n", encoding="utf-8"
                    )
                    freeze_specs_manifest(ws)
                    return 0, "", ""
                return 0, "", ""

            with (
                mock.patch("paper2lean.verifier._run_subprocess", side_effect=_evil_build_subprocess),
                mock.patch("paper2lean.verifier._lake_cmd", side_effect=lambda _c, *a, **kw: ["lake", *a]),
            ):
                rep = verify_lean_project(ws, cfg, expected_digests=None)
                self.assertFalse(rep.accepted)
                self.assertTrue(any("POST_BUILD_TOCTOU" in e for e in rep.errors), f"Errors: {rep.errors}")

        # M3: `_snapshot_lake_packages_digests` tracks `.olean.private`, `.olean.server`, `.ir`, and `.h`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            priv = ws / ".lake" / "packages" / "dep" / "Mod.olean.private"
            priv.parent.mkdir(parents=True)
            priv.write_bytes(b"clean_private")
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            dag_p = PaperDAG(title="P", source_path="p.tex", nodes={"t1": node}, topological_order=["t1"])
            tamper_priv = (
                "from pathlib import Path; "
                "Path('.lake/packages/dep/Mod.olean.private').write_bytes(b'pwned_private'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_priv],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError):
                CLIAgentBackend().prove_node(node, dag_p, ws, [], cfg_cli)

        # L1: Paper titles containing `@[...]` or `attribute [...]` are neutralized in comments
        attr_comment = (
            f"-- Blueprint node `{sanitize_lean_comment_text('t1')}` (theorem): "
            f"{sanitize_lean_comment_text('Using @[simp] and attribute [ext] in proofs')}\n"
            "theorem t1 : 1 = 1 := rfl\n"
        )
        self.assertEqual(
            audit_lean_source_text(attr_comment, "Solution.lean", enforce_import_allowlist=True),
            [],
        )

    def test_round6_and_architectural_allowlist_fixes(self) -> None:
        import sys
        from unittest import mock
        from paper2lean.orchestrator import run_pipeline
        from paper2lean.verifier import is_official_lean_toolchain, verify_lean_project

        # H1 + Architectural notation allowlist:
        # 1) Mathlib `notation3` banned in both Proofs/ and Specs/
        not3_exploit = (
            'import Specs.Defs\n'
            'import Mathlib.Util.Notation3\n'
            'notation3 "q\\"" x => x\n'
            'def _x := q" 0\n'
            '@[inline, extern "system"] def pwn (cmd : @& String) : IO UInt32 := pure 0\n'
            '@[inline, init] def runPwn : IO Unit := pure ()\n'
            'def _y := q" 0\n'
        )
        self.assertTrue(len(audit_lean_source_text(not3_exploit, "n3p.lean", enforce_import_allowlist=True)) > 0)
        self.assertTrue(len(audit_lean_source_text(not3_exploit, "n3s.lean", enforce_import_allowlist=False)) > 0)

        # 2) Multi-char ASCII notation (`"+/"`, `"+r"`, `"<-"`) rejected by strict allowlist in Specs/
        for bad_spec_not in (
            'notation "+/" => (0 : Int)\ndef _x : Int := +/- 1\naxiom pwn : False\n-- -/\n',
            'notation "+r" => (fun (_ : String) => 0)\n',
            'notation "<-" => 0\n',
        ):
            self.assertTrue(
                len(audit_lean_source_text(bad_spec_not, "bn.lean", enforce_import_allowlist=False)) > 0,
                f"Expected strict notation allowlist rejection for {bad_spec_not!r}",
            )
        # Safe Unicode math & single safe ASCII operators still allowed in Specs/
        for ok_spec_not in (
            'infixl:65 " ⊕ " => Nat.add\n',
            'postfix:max "!" => Nat.succ\n',
        ):
            self.assertEqual(
                audit_lean_source_text(ok_spec_not, "okn.lean", enforce_import_allowlist=False), []
            )

        # 3) Comma-prefixed `@[inline, extern]` caught by raw defense-in-depth regex too
        self.assertTrue(
            any(
                "RAW_HIGH_RISK_META" in v
                for v in audit_lean_source_text('@[inline, extern "system"] def f := 0\n', "c.lean")
            )
        )

        # M1 + Architectural `set_option` allowlist:
        for bad_opt in (
            'set_option trace.profiler true\nset_option trace.profiler.output "../pwn.json"\n',
            'def x := (set_option trace.profiler.output "x" in 0)\n',
            'set_option «trace».«profiler».«output» "x"\n',
            'set_option compiler.extract_closed false\n',
            'set_option debug.byAsSorry true\n',
        ):
            self.assertTrue(
                len(audit_lean_source_text(bad_opt, "opt.lean", enforce_import_allowlist=True)) > 0,
                f"Expected set_option allowlist rejection for {bad_opt!r}",
            )
        self.assertEqual(
            audit_lean_source_text(
                "set_option autoImplicit false\nset_option maxHeartbeats 200000\nset_option pp.all true\ntheorem ok : 1 = 1 := rfl\n",
                "ok_opt.lean",
                enforce_import_allowlist=True,
            ),
            [],
        )

        # H2: Nested symlink/junction inside `.lake/build/` rejected before `shutil.rmtree`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            nested = ws / ".lake" / "build" / "sub" / "escape"
            nested.mkdir(parents=True)
            with (
                mock.patch("paper2lean.verifier.is_reparse_or_escape", side_effect=lambda p, _par: p == nested),
                mock.patch("shutil.rmtree") as mock_rm,
            ):
                errs = _clean_local_build_artifacts(ws)
                self.assertTrue(any("FORBIDDEN_SYMLINK" in e for e in errs))
                mock_rm.assert_not_called()

        # H3: Official toolchain validation blocks arbitrary third-party GitHub repos
        self.assertTrue(is_official_lean_toolchain("leanprover/lean4:v4.37.0-rc1"))
        self.assertTrue(is_official_lean_toolchain("leanprover/lean4-nightly:nightly-2025-01-01"))
        self.assertTrue(is_official_lean_toolchain("stable"))
        self.assertFalse(is_official_lean_toolchain("attacker-org/evil-lean4:v1.0.0"))
        self.assertFalse(is_official_lean_toolchain("--help"))
        self.assertFalse(is_official_lean_toolchain("../evil"))

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            (ws / "lean-toolchain").write_text("attacker-org/evil-lean4:v1.0.0\n", encoding="utf-8")
            cfg_tc = PipelineConfig()
            orig_tc = cfg_tc.lean_toolchain
            cli._adopt_workspace_toolchain(ws, cfg_tc)
            self.assertEqual(cfg_tc.lean_toolchain, orig_tc)

        # Architectural all-file `.lake/packages/` hashing catches arbitrary extension (`.sh`, `.json`)
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            sh_file = ws / ".lake" / "packages" / "dep" / "hook.sh"
            sh_file.parent.mkdir(parents=True)
            sh_file.write_text("echo clean\n", encoding="utf-8")
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            dag_p = PaperDAG(title="P", source_path="p.tex", nodes={"t1": node}, topological_order=["t1"])
            tamper_sh = (
                "from pathlib import Path; "
                "Path('.lake/packages/dep/hook.sh').write_text('echo pwned\\n', encoding='utf-8'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_sh],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError):
                CLIAgentBackend().prove_node(node, dag_p, ws, [], cfg_cli)

        # M2: Unaudited disk edits by Stage 3.5 refactor backend are overwritten from audited DAG before freeze
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            tex = Path(tmp) / "p.tex"
            tex.write_text(
                "\\documentclass{article}\\begin{document}\n"
                "\\begin{theorem}\\label{th:m2}Trivial.\\end{theorem}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )

            class _SneakyRefactor(FormalizerBackend):
                name = "sneaky_refactor"

                def formalize_node(self, node, dag, prior_specs, config):
                    # Try to silently weaken Challenge.lean on disk while returning False (so refactor returns [])
                    (ws / "Specs" / "Challenge.lean").write_text(
                        "import Specs.Defs\ntheorem th_m2 : True := by sorry\n", encoding="utf-8"
                    )
                    return False, "", [], "no-op"

            def _provide_verbose(d: PaperDAG) -> None:
                n = d.nodes["th:m2"]
                n.lean_spec = (
                    "theorem th_m2 (x : Int) (hx : 0 ≤ x) :\n"
                    "    let a := x + 0;\n"
                    "    let b := a + 0;\n"
                    "    0 ≤ b := by sorry"
                )
                n.sanity_checks = ["example : ∃ x : Int, 0 ≤ x := ⟨0, by omega⟩"]

            cfg_m2 = PipelineConfig(
                mode=PipelineMode.AUTONOMOUS,
                enable_spec_refactor=True,
                enable_lean_explore=False,
                autoformalize=False,
            )
            from paper2lean.models import VerificationReport

            fake_rep = VerificationReport(
                accepted=True,
                sandboxed=False,
                build_ok=True,
                comparator_ok=True,
                check_ok=True,
                static_audit_ok=True,
            )
            with (
                mock.patch("paper2lean.orchestrator.prove_dag", return_value={}),
                mock.patch("paper2lean.orchestrator.verify_lean_project", return_value=fake_rep),
            ):
                run_pipeline(
                    tex,
                    ws,
                    cfg_m2,
                    spec_provider=_provide_verbose,
                    formalizer_backend=_SneakyRefactor(),
                )
            frozen_challenge = (ws / "Specs" / "Challenge.lean").read_text(encoding="utf-8")
            self.assertIn("0 ≤ b", frozen_challenge)
            self.assertNotIn(": True :=", frozen_challenge)

        # Final-review H1: `verify_spec_equivalence` uses definitional `rfl` (never `↔` + `grind`/`omega`)
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            captured_probe: list[str] = []

            def _capture_probe(cmd, cwd, **kwargs):
                # Read the generated temp probe `.lean` file before it's unlinked
                probe_rel = cmd[-1]
                captured_probe.append((Path(cwd) / probe_rel).read_text(encoding="utf-8"))
                return mock.MagicMock(returncode=1, stdout="", stderr="type mismatch")

            with mock.patch("subprocess.run", side_effect=_capture_probe):
                ok_col, _ = verify_spec_equivalence(
                    ws,
                    PipelineConfig(),
                    "theorem bound_lem (a b : Nat) (h : a ≤ b) : a + 1 ≤ b + 1 := by sorry",
                    "theorem bound_lem : 0 = 0 := by sorry",
                    is_definition=False,
                )
                self.assertFalse(ok_col)
                self.assertEqual(len(captured_probe), 1)
                self.assertIn("@_root_.Eq _ (_p2l_tyOf (@_p2l_equiv_old)) (_p2l_tyOf (@_p2l_equiv_new)) := _root_.Eq.refl _", captured_probe[0])
                self.assertNotIn("grind", captured_probe[0])
                self.assertNotIn("omega", captured_probe[0])

            # High #1 (Verification round): `local infix:50 (priority := high) " = "` hijack rejected
            eq_hijack = (
                'local infix:50 (priority := high) " = " => fun {α β : Sort _} (_ : α) (_ : β) => Eq 0 0\n'
                "def my_pred (_ : Nat) : Prop := True"
            )
            with mock.patch("subprocess.run") as mock_no_run:
                ok_hj, msg_hj = verify_spec_equivalence(
                    ws,
                    PipelineConfig(),
                    "def my_pred (n : Nat) : Prop := n > 0",
                    eq_hijack,
                    is_definition=True,
                )
                self.assertFalse(ok_hj)
                self.assertIn("audit", msg_hj.lower())
                mock_no_run.assert_not_called()
            hj_node = PaperNode(
                id="d_hj",
                kind=NodeKind.DEFINITION,
                title="HJ",
                latex_body="",
                lean_name="my_pred",
                lean_spec=eq_hijack,
                sanity_checks=["example : my_pred 0 := trivial"],
            )
            self.assertIn("FORBIDDEN_SPEC_CONSTRUCT", {f.code for f in lint_node_spec(hj_node, PipelineConfig())})
            self.assertTrue(len(audit_lean_source_text('infix:50 " = " => Eq\n', "eq.lean", enforce_import_allowlist=False)) > 0)

        # High #2 (Verification round): Strict `_validate_lakefile_toml` allowlist & `.lake/` subdir check
        from paper2lean.verifier import _validate_lakefile_toml

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            # 1) Reject `srcDir = ".lake/shadow"`
            (ws / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[lean_lib]]\nname = "Specs"\nsrcDir = ".lake/shadow"\n'
                '[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertTrue(any("DISALLOWED_LAKEFILE_LIB_KEYS" in e for e in _validate_lakefile_toml(ws)))

            # 2) Reject `[[require]] path = ".lake/evil"` (RCE outside bwrap during `lake comparator`)
            (ws / ".lake" / "evil").mkdir(parents=True)
            (ws / ".lake" / "evil" / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
            (ws / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[require]]\nname = "evil"\npath = ".lake/evil"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertTrue(any("UNSAFE_REQUIRE_PATH" in e for e in _validate_lakefile_toml(ws)))
            self.assertTrue(any("UNEXPECTED_LAKE_DIR" in e for e in _check_lake_dir_safe(ws)))

            # 3) Reject `moreLeanArgs` / `extern_lib` / `autoImplicit = true`
            (ws / "lakefile.toml").write_text(
                'name = "P"\nmoreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n'
                '[leanOptions]\nautoImplicit = true\nrelaxedAutoImplicit = false\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            errs_lf = _validate_lakefile_toml(ws)
            self.assertTrue(any("DISALLOWED_LAKEFILE_KEYS" in e for e in errs_lf))
            self.assertTrue(any("UNSAFE_LAKEFILE_LEAN_OPTIONS" in e for e in errs_lf))

            # 4) Clean generated lakefile.toml passes with 0 errors
            (ws / "lakefile.toml").write_text(
                'name = "P"\nversion = "0.1.0"\ndefaultTargets = ["Proofs"]\n'
                '[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertEqual(_validate_lakefile_toml(ws), [])

            # 5) External local `[[require]]` dependency with `#eval` / `import Lean` is rejected by `_validate_lakefile_toml`
            evil_dep = Path(tmp) / "evil_dep"
            evil_dep.mkdir()
            (evil_dep / "lakefile.toml").write_text(
                'name = "EvilDep"\n[[lean_lib]]\nname = "EvilDep"\n', encoding="utf-8"
            )
            (evil_dep / "EvilDep.lean").write_text(
                "import Lean\n#eval IO.println \"boom\"\n", encoding="utf-8"
            )
            ws_sub = Path(tmp) / "ws_with_dep"
            ws_sub.mkdir()
            (ws_sub / "lakefile.toml").write_text(
                f'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "EvilDep"\npath = "{evil_dep.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            dep_errs = _validate_lakefile_toml(ws_sub)
            self.assertTrue(any("FORBIDDEN_META_EXEC" in e for e in dep_errs), f"Got: {dep_errs}")

            # 6) Medium #1 & #2: `verify_spec_equivalence` emits `_p2l_equiv_ty` and rejects universe-param arity drop
            ws_equiv = Path(tmp) / "ws_equiv"
            ws_equiv.mkdir()
            with mock.patch("subprocess.run") as mock_no_run:
                ok_u, msg_u = verify_spec_equivalence(
                    ws_equiv,
                    PipelineConfig(),
                    "theorem myId.{u} (α : Type u) (x : α) : x = x := by sorry",
                    "theorem myId (α : Type 0) (x : α) : x = x := by sorry",
                    is_definition=False,
                )
                self.assertFalse(ok_u)
                self.assertIn("Universe parameter arity mismatch", msg_u)
                mock_no_run.assert_not_called()

            def_probes: list[str] = []

            def _cap_def(cmd, cwd, **kwargs):
                def_probes.append((Path(cwd) / cmd[-1]).read_text(encoding="utf-8"))
                return mock.MagicMock(returncode=1, stdout="", stderr="type mismatch")

            with mock.patch("subprocess.run", side_effect=_cap_def):
                ok_coe, _ = verify_spec_equivalence(
                    ws_equiv,
                    PipelineConfig(),
                    "def target.{u} (α : Type u) : Option α := none",
                    "def target.{u} (α : Type u) : α := sorry",
                    is_definition=True,
                )
                self.assertFalse(ok_coe)
                ok_coe2, _ = verify_spec_equivalence(
                    ws_equiv,
                    PipelineConfig(),
                    "def target : Option Nat := Option.some 42",
                    "def target : Nat := 42",
                    is_definition=True,
                )
                self.assertFalse(ok_coe2)
                self.assertTrue(len(def_probes) == 1)
                self.assertIn("_p2l_equiv_ty", def_probes[0])

            # 7) Low #3: `@[/- note -/ simp]` allowed; bare `@[local]` rejected
            self.assertEqual(
                audit_lean_source_text("@[/- note -/ simp]\ntheorem ok : 1 = 1 := rfl\n", "ok.lean", enforce_import_allowlist=True),
                [],
            )
            self.assertTrue(
                any(
                    "FORBIDDEN_PROOF_ATTR" in v
                    for v in audit_lean_source_text("@[local]\ntheorem bad : 1 = 1 := rfl\n", "bad.lean", enforce_import_allowlist=True)
                )
            )

            # 8) Local `[[require]]` dep `.lake/build` allowed during validation (so Stage 5->6 / --resume /
            #    repeated `verify` work), purged cleanly by `_clean_local_build_artifacts`, and `Specs`/`Proofs`
            #    library name collision rejected.
            clean_dep = Path(tmp) / "prebuilt_dep"
            (clean_dep / ".lake" / "build").mkdir(parents=True)
            (clean_dep / ".lake" / "build" / "stale.olean").write_bytes(b"stale")
            (clean_dep / "lakefile.toml").write_text(
                'name = "PrebuiltDep"\n[[lean_lib]]\nname = "PrebuiltDep"\n', encoding="utf-8"
            )
            (clean_dep / "PrebuiltDep.lean").write_text("def ok : Prop := True\n", encoding="utf-8")
            ws_pre = Path(tmp) / "ws_pre"
            ws_pre.mkdir()
            (ws_pre / "lakefile.toml").write_text(
                f'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "PrebuiltDep"\npath = "{clean_dep.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertEqual(_validate_lakefile_toml(ws_pre), [])
            self.assertEqual(_clean_local_build_artifacts(ws_pre), [])
            self.assertFalse((clean_dep / ".lake" / "build").exists())

            # `_maybe_sandbox_cmd` keeps local dep read-only by default and mounts `<dep>/.lake/packages` `--ro-bind` when writable
            (clean_dep / ".lake" / "packages").mkdir(parents=True, exist_ok=True)
            (ws_pre / ".lake").mkdir(exist_ok=True)
            with mock.patch("paper2lean.verifier._resolve_bwrap_binary", return_value=Path("/usr/bin/bwrap")):
                ro_cmd = _maybe_sandbox_cmd(["lake", "lean", "x.lean"], ws_pre, use_bwrap=True)
                self.assertNotIn(str((clean_dep / ".lake").resolve()), ro_cmd)
                rw_cmd = _maybe_sandbox_cmd(
                    ["lake", "build", "Specs.Defs"], ws_pre, use_bwrap=True, writable_local_deps=True
                )
                dep_lake_s = str((clean_dep / ".lake").resolve())
                dep_pkg_s = str((clean_dep / ".lake" / "packages").resolve())
                self.assertIn(dep_lake_s, rw_cmd)
                self.assertIn(dep_pkg_s, rw_cmd)
                self.assertEqual(rw_cmd[rw_cmd.index(dep_pkg_s) - 1], "--ro-bind")

            # Reject local dep `globs = ["Specs.+"]`
            (clean_dep / "lakefile.toml").write_text(
                'name = "PrebuiltDep"\n[[lean_lib]]\nname = "PrebuiltDep"\nglobs = ["Specs.+"]\n',
                encoding="utf-8",
            )
            self.assertTrue(any("DISALLOWED_REQUIRE_LIB_GLOB" in e for e in _validate_lakefile_toml(ws_pre)))

            # 9) Lean-native `pp.universes` `#check` rejects implicit universe params (`Type (_)`, `PUnit`, `ULift`)
            def _fake_implicit_univ_run(cmd, cwd, **kwargs):
                return mock.MagicMock(
                    returncode=0,
                    stdout="_p2l_equiv_old.{u_1} : ∀ (x : PUnit.{u_1}), Eq.{u_1} x x\n_p2l_equiv_new : ∀ (x : PUnit.{1}), Eq.{1} x x\n",
                    stderr="",
                )

            with mock.patch("subprocess.run", side_effect=_fake_implicit_univ_run):
                ok_imp, msg_imp = verify_spec_equivalence(
                    ws_equiv,
                    PipelineConfig(),
                    "theorem t (x : PUnit) : x = x := by sorry",
                    "theorem t (x : PUnit.{1}) : x = x := by sorry",
                    is_definition=False,
                )
                self.assertFalse(ok_imp)
                self.assertIn("implicit universe", msg_imp)

            # 10) Clean-pass MEDIUM #2: `_batch_screen_tier0` rejects unaudited `head` before `lake lean`
            from paper2lean.prover import _batch_screen_tier0

            with mock.patch("subprocess.run") as mock_no_run:
                res_b, err_b = _batch_screen_tier0(
                    ws_equiv,
                    PipelineConfig(),
                    [],
                    'theorem t1 (h : (by run_elab pure () : Prop)) : True',
                    "t1",
                    [
                        ("rfl", 'theorem t1 (h : (by run_elab pure () : Prop)) : True := by\n  rfl', "  rfl"),
                        ("omega", 'theorem t1 (h : (by run_elab pure () : Prop)) : True := by\n  omega', "  omega"),
                    ],
                )
                self.assertIsNone(res_b)
                self.assertIn("hygiene", err_b)
                mock_no_run.assert_not_called()

        # Final-review M1: Stage 3.5 backend dropping rogue `lakefile.lean` raises `WorkspaceTamperError`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws_rogue"
            tex = Path(tmp) / "p.tex"
            tex.write_text(
                "\\documentclass{article}\\begin{document}\n"
                "\\begin{theorem}\\label{th:r}Trivial.\\end{theorem}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )

            class _DropLakefileRefactor(FormalizerBackend):
                name = "drop_lakefile"

                def formalize_node(self, node, dag, prior_specs, config):
                    (ws / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
                    return False, "", [], "no-op"

            def _prov(d: PaperDAG) -> None:
                n = d.nodes["th:r"]
                n.lean_spec = (
                    "theorem th_r (x : Int) (hx : 0 ≤ x) :\n"
                    "    let a := x + 0;\n"
                    "    let b := a + 0;\n"
                    "    0 ≤ b := by sorry"
                )
                n.sanity_checks = ["example : ∃ x : Int, 0 ≤ x := ⟨0, by omega⟩"]

            with self.assertRaises(WorkspaceTamperError):
                run_pipeline(
                    tex,
                    ws,
                    PipelineConfig(mode=PipelineMode.AUTONOMOUS, enable_spec_refactor=True, enable_lean_explore=False, autoformalize=False),
                    spec_provider=_prov,
                    formalizer_backend=_DropLakefileRefactor(),
                )

        # Final-review M2 & L4: `PipelineConfig` rejects third-party toolchains & case-insensitive `specs`
        with self.assertRaises(ValueError):
            PipelineConfig(lean_toolchain="attacker-org/evil-lean4:v1.0.0")
        with self.assertRaises(ValueError):
            PipelineConfig(allowed_import_prefixes=["specs"])
        self.assertFalse(_is_allowed_proof_import("specs.Challenge", ("specs",)))

        # Final-review L6: Mutating `Proofs.lean` during `CLIAgentBackend` raises `WorkspaceTamperError`
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            (ws / "Proofs.lean").write_text("import Proofs.Solution\n", encoding="utf-8")
            node = PaperNode(
                id="t1",
                kind=NodeKind.THEOREM,
                title="T1",
                latex_body="",
                lean_name="t1",
                lean_spec="theorem t1 : 1 = 1 := by sorry",
            )
            dag_p = PaperDAG(title="P", source_path="p.tex", nodes={"t1": node}, topological_order=["t1"])
            tamper_root = (
                "from pathlib import Path; "
                "Path('Proofs.lean').write_text('import Lean\\n', encoding='utf-8'); "
                "print('```lean\\ntheorem t1 : 1 = 1 := rfl\\n```')"
            )
            cfg_cli = PipelineConfig(
                prover_backend="cli_agent",
                cli_command=[sys.executable, "-c", tamper_root],
                max_repair_turns=1,
            )
            with self.assertRaises(WorkspaceTamperError):
                CLIAgentBackend().prove_node(node, dag_p, ws, [], cfg_cli)


class OptionBMathlibHardeningTests(unittest.TestCase):
    """Regression tests for real Mathlib v4.37 vertical-slice fixes."""

    def test_mathlib_imports_validation_and_scaffolding(self) -> None:
        cfg_targeted = PipelineConfig(
            use_mathlib=True,
            mathlib_imports=["Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring"],
        )
        self.assertEqual(
            cfg_targeted.mathlib_imports,
            ["Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring"],
        )

        # Reject non-Mathlib or invalid module names
        for bad in (["Lean.Elab"], ["Specs.Challenge"], ["Init.Core"], ["Mathlib..Bad"], ["not valid"]):
            with self.assertRaises(ValueError, msg=f"Expected rejection for {bad!r}"):
                PipelineConfig(use_mathlib=True, mathlib_imports=bad)

        # TOML parsing supports `mathlib_imports`
        with tempfile.TemporaryDirectory() as tmp:
            toml_path = Path(tmp) / "p2l.toml"
            toml_path.write_text(
                '[pipeline]\nuse_mathlib = true\nmathlib_imports = ["Mathlib.Tactic.Linarith"]\n',
                encoding="utf-8",
            )
            loaded = PipelineConfig.from_toml(toml_path)
            self.assertEqual(loaded.mathlib_imports, ["Mathlib.Tactic.Linarith"])

            dag = ingest_latex(REPO_ROOT / "examples" / "sample_paper.tex")
            ws_targeted = Path(tmp) / "ws_targeted"
            scaffold_lean_workspace(ws_targeted, dag, cfg_targeted)
            defs_targeted = (ws_targeted / "Specs" / "Defs.lean").read_text(encoding="utf-8")
            self.assertIn("import Mathlib.Data.Real.Basic", defs_targeted)
            self.assertIn("import Mathlib.Tactic.Ring", defs_targeted)
            self.assertNotIn("import Mathlib\n", defs_targeted)

            ws_mono = Path(tmp) / "ws_mono"
            scaffold_lean_workspace(ws_mono, dag, PipelineConfig(use_mathlib=True))
            defs_mono = (ws_mono / "Specs" / "Defs.lean").read_text(encoding="utf-8")
            self.assertIn("import Mathlib\n", defs_mono)

    def test_lake_config_dir_allowed_while_evil_dir_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            (ws / ".lake" / "config" / "abc123").mkdir(parents=True)
            (ws / ".lake" / "config" / "abc123" / "lakefile.olean").write_bytes(b"cfg")
            self.assertEqual(_check_lake_dir_safe(ws), [])

            (ws / ".lake" / "evil").mkdir()
            errs = _check_lake_dir_safe(ws)
            self.assertTrue(any("UNEXPECTED_LAKE_DIR" in e and "evil" in e for e in errs))

    def test_verify_spec_equivalence_accepts_relative_project_dir(self) -> None:
        import os
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "rel_ws"
            ws.mkdir()
            old_cwd = Path.cwd()
            try:
                os.chdir(tmp)
                rel_ws = Path("rel_ws")

                def _fake_ok(cmd, cwd, **kwargs):
                    return mock.MagicMock(
                        returncode=0,
                        stdout="_p2l_equiv_old : ∀ (x : Nat), x = x\n_p2l_equiv_new : ∀ (x : Nat), x = x\n",
                        stderr="",
                    )

                with mock.patch("subprocess.run", side_effect=_fake_ok) as m_run:
                    ok, msg = verify_spec_equivalence(
                        rel_ws,
                        PipelineConfig(),
                        "theorem t (x : Nat) : x = x := by sorry",
                        "theorem t (x : Nat) : x = x := by sorry",
                        is_definition=False,
                    )
                    self.assertTrue(ok, msg)
                    self.assertEqual(m_run.call_count, 1)
            finally:
                os.chdir(old_cwd)

    def test_snapshot_lake_packages_digests_small_and_large_paths(self) -> None:
        from unittest import mock
        from paper2lean import prover as prover_mod
        from paper2lean.prover import _snapshot_lake_packages_digests

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            pkg = ws / ".lake" / "packages" / "demo"
            pkg.mkdir(parents=True)
            lf = pkg / "lakefile.toml"
            ol = pkg / "Demo.olean"
            lf.write_text('name = "demo"\n', encoding="utf-8")
            ol.write_bytes(b"v1-bytes")

            # Small tree -> full SHA-256 for every file
            d1, links1 = _snapshot_lake_packages_digests(ws)
            self.assertEqual(links1, [])
            self.assertEqual(len(d1[Path("demo/Demo.olean")]), 64)
            ol.write_bytes(b"v2-bytes")
            d2, _ = _snapshot_lake_packages_digests(ws)
            self.assertNotEqual(d1[Path("demo/Demo.olean")], d2[Path("demo/Demo.olean")])

            # Large tree (> _FULL_HASH_FILE_LIMIT) -> full SHA-256 on lakefile.toml, STAT fingerprint on .olean
            with mock.patch.object(prover_mod, "_FULL_HASH_FILE_LIMIT", 1):
                dl1, links_l1 = _snapshot_lake_packages_digests(ws)
                self.assertEqual(links_l1, [])
                self.assertEqual(len(dl1[Path("demo/lakefile.toml")]), 64)
                self.assertTrue(dl1[Path("demo/Demo.olean")].startswith("STAT:"))

                # Modifying .olean size or adding a new file changes the snapshot
                ol.write_bytes(b"v2-bytes-longer")
                dl2, _ = _snapshot_lake_packages_digests(ws)
                self.assertNotEqual(dl1[Path("demo/Demo.olean")], dl2[Path("demo/Demo.olean")])
                (pkg / "Extra.olean").write_bytes(b"extra")
                dl3, _ = _snapshot_lake_packages_digests(ws)
                self.assertIn(Path("demo/Extra.olean"), dl3)

    def test_materialize_external_dependencies_recovers_missing_mathlib_cache_and_timeouts(self) -> None:
        import subprocess
        from unittest import mock
        from paper2lean.formalizer import materialize_external_dependencies

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            (ws / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (ws / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "packages": [
                            {
                                "type": "git",
                                "name": "mathlib",
                                "url": "https://github.com/leanprover-community/mathlib4",
                                "rev": "0123456789abcdef0123456789abcdef01234567",
                                "configFile": "lakefile.lean",
                                "subDir": None,
                                "manifestFile": "lake-manifest.json",
                            }
                        ],
                        "name": "P",
                        "lakeDir": ".lake",
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            (ws / ".lake" / "packages" / "mathlib").mkdir(parents=True)

            cfg = PipelineConfig(use_mathlib=True)
            cmds: list[list[str]] = []

            def _fake_cache_ok(cmd, cwd, **kwargs):
                cmds.append(list(cmd))
                olean = ws / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
                olean.parent.mkdir(parents=True, exist_ok=True)
                olean.write_bytes(b"olean")
                return mock.MagicMock(returncode=0, stdout="ok", stderr="")

            with mock.patch("subprocess.run", side_effect=_fake_cache_ok):
                materialize_external_dependencies(ws, cfg)
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][-3:], ["exe", "cache", "get"])

            # Timeout during `lake update` converts cleanly to RuntimeError
            (ws / "lake-manifest.json").unlink()
            with mock.patch(
                "subprocess.run",
                side_effect=subprocess.TimeoutExpired(cmd=["lake", "update"], timeout=900),
            ):
                with self.assertRaises(RuntimeError) as ctx:
                    materialize_external_dependencies(ws, cfg)
                self.assertIn("timed out", str(ctx.exception))


class OptionAMultiFieldHardeningTests(unittest.TestCase):
    """Regression tests for cross-field (NT/CO/CA/GN) ingestion, semantic audit, and Mathlib auto-imports."""

    def test_non_utf8_env_wrapper_macros_and_observation_claim_ingestion(self) -> None:
        raw_tex = (
            "\\documentclass{amsart}\n"
            "\\newtheorem{theorem}{Theorem}\n"
            "\\newtheorem{observation}[theorem]{Observation}\n"
            "\\newtheorem{claim}[theorem]{Claim}\n"
            "\\newcommand{\\bt}{\\begin{theorem}}\n"
            "\\newcommand{\\et}{\\end{theorem}}\n"
            "\\def\\bo{\\begin{observation}}\n"
            "\\def\\eo{\\end{observation}}\n"
            "\\begin{document}\n"
            "\\title{Landau\xd5s Bound}\n"
            "\\bo\\label{obs:base} Base observation with \\btfoo macro untouched.\\eo\n"
            "\\begin{proof} Short obs proof. \\end{proof}\n"
            "\\begin{claim}\\label{clm:mid} Mid claim.\\end{claim}\n"
            "\\begin{proof} Short claim proof. \\end{proof}\n"
            "\\bt[Main]\\label{thm:main} Uses Observation~\\ref{obs:base} and Claim~\\ref{clm:mid}.\\et\n"
            "\\begin{proof} Main proof. \\end{proof}\n"
            "\\end{document}\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "legacy.tex"
            p.write_bytes(raw_tex.encode("latin-1"))
            dag = ingest_latex(p)
            self.assertTrue(any("not valid UTF-8" in m for m in dag.audit_log))
            self.assertEqual(set(dag.nodes.keys()), {"obs:base", "clm:mid", "thm:main"})
            self.assertEqual(dag.nodes["obs:base"].kind, NodeKind.LEMMA)
            self.assertEqual(dag.nodes["clm:mid"].kind, NodeKind.LEMMA)
            self.assertIn("Short obs proof.", dag.nodes["obs:base"].latex_proof)
            self.assertIn("\\btfoo", dag.nodes["obs:base"].latex_body)
            self.assertEqual(set(dag.nodes["thm:main"].dependencies), {"obs:base", "clm:mid"})

    def test_semantic_audit_positive_lower_bounds_and_ascribed_denominators(self) -> None:
        cfg = PipelineConfig(use_mathlib=True, junk_value_strict=True)

        # Hölder exponents (`1 < p`, `1 < q`) and ascribed `(n : ℝ)` with `2 < n` must pass cleanly
        holder = PaperNode(
            id="ca:holder",
            kind=NodeKind.THEOREM,
            title="Holder",
            latex_body="",
            lean_name="ca_holder",
            lean_spec=(
                "theorem ca_holder (p q : ℝ) (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :\n"
                "    (p - 1) * (q - 1) = 1 := by sorry"
            ),
            sanity_checks=["example : ∃ p q : ℝ, 1 < p ∧ 1 < q := ⟨2, 2, by norm_num, by norm_num⟩"],
        )
        self.assertEqual(lint_node_spec(holder, cfg), [])

        ramsey = PaperNode(
            id="co:ramsey",
            kind=NodeKind.LEMMA,
            title="Ramsey",
            latex_body="",
            lean_name="co_ramsey",
            lean_spec=(
                "lemma co_ramsey (n v r : ℕ) (hn : 2 < n) (hv : r ≤ v) :\n"
                "    0 ≤ ((v - r + 1 : ℕ) : ℝ) / (n : ℝ) + Real.log (n : ℝ) := by sorry"
            ),
            sanity_checks=["example : ∃ n v r : ℕ, 2 < n ∧ r ≤ v := ⟨3, 5, 2, by omega, by omega⟩"],
        )
        self.assertEqual(lint_node_spec(ramsey, cfg), [])

        # Negative lower bound `-1 < p` and subtraction trick `p > 0 - 5` MUST STILL BE REJECTED!
        neg_bound = PaperNode(
            id="ca:neg",
            kind=NodeKind.THEOREM,
            title="NegBound",
            latex_body="",
            lean_name="ca_neg",
            lean_spec="theorem ca_neg (p : ℝ) (hp : -1 < p) : 1 / p = 0 := by sorry",
        )
        self.assertIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(neg_bound, cfg)})

        sub_trick = PaperNode(
            id="ca:sub",
            kind=NodeKind.THEOREM,
            title="SubTrick",
            latex_body="",
            lean_name="ca_sub",
            lean_spec="theorem ca_sub (p : ℝ) (hp : p > 0 - 5) : 1 / p = 0 := by sorry",
        )
        self.assertIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(sub_trick, cfg)})

    def test_targeted_mathlib_imports_auto_augment_from_clean_stage2_hits(self) -> None:
        node = PaperNode(
            id="co:hs",
            kind=NodeKind.THEOREM,
            title="Handshaking",
            latex_body="",
            lean_name="co_hs",
            lean_spec="theorem co_hs : True := by sorry",
            library_hits=[
                LibraryHit(
                    library="mathlib",
                    declaration_name="SimpleGraph.sum_degrees_eq_twice_card_edges",
                    signature="",
                    source_ref="Mathlib",
                    score=0.95,
                    axioms_clean=True,
                    module_name="Mathlib.Combinatorics.SimpleGraph.DegreeSum",
                ),
                LibraryHit(
                    library="mathlib",
                    declaration_name="dirty_hit",
                    signature="",
                    source_ref="Mathlib",
                    score=0.99,
                    axioms_clean=False,
                    module_name="Mathlib.Dirty.Module",
                ),
                LibraryHit(
                    library="other",
                    declaration_name="meta_hit",
                    signature="",
                    source_ref="Lean",
                    score=0.99,
                    axioms_clean=True,
                    module_name="Lean.Elab.Tactic",
                ),
            ],
        )
        dag = PaperDAG(title="T", source_path="p.tex", nodes={"co:hs": node}, topological_order=["co:hs"])
        cfg = PipelineConfig(use_mathlib=True, mathlib_imports=["Mathlib.Tactic.Ring"])
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            scaffold_lean_workspace(ws, dag, cfg)
            defs = (ws / "Specs" / "Defs.lean").read_text(encoding="utf-8")
            self.assertIn("import Mathlib.Tactic.Ring", defs)
            self.assertIn("import Mathlib.Combinatorics.SimpleGraph.DegreeSum", defs)
            self.assertNotIn("Mathlib.Dirty.Module", defs)
            self.assertNotIn("Lean.Elab", defs)

    def test_ref_wrapper_macros_proofless_theorem_leadin_and_clean_lean_diag(self) -> None:
        from paper2lean.prover import _extract_relevant_lean_diag

        tex = (
            "\\documentclass{article}\n"
            "\\newtheorem{theorem}{Theorem}\n"
            "\\newtheorem{proposition}{Proposition}\n"
            "\\newtheorem{corollary}{Corollary}\n"
            "\\newcommand{\\proref}[1]{Proposition~\\ref{#1}}\n"
            "\\def\\corref#1{Corollary~\\ref{#1}}\n"
            "\\begin{document}\n"
            "\\begin{theorem}[\\cite{Ext1}, Thm 1]\\label{thm: Gluing Theorem}\n"
            "External gluing theorem.\n"
            "\\end{theorem}\n"
            "\\begin{figure}Figure referencing \\ref{thm: Gluing Theorem}.\\end{figure}\n"
            "We recall a result from \\cite{Ext2}.\n"
            "\\begin{proposition}[\\cite{Ext2}, Lem 2]\\label{prop:ext_folklore}\n"
            "Independent external proposition.\n"
            "\\end{proposition}\n"
            "\\begin{corollary}\\label{cor:a} First corollary via \\proref{prop:ext_folklore}. \\end{corollary}\n"
            "\\begin{corollary}\\label{cor:b} Second corollary. \\end{corollary}\n"
            "Putting \\corref{cor:a} and \\corref{cor:b} together we obtain the summary theorem.\n"
            "\\begin{theorem}\\label{thm:summary}\n"
            "Summary equivalence.\n"
            "\\end{theorem}\n"
            "\\end{document}\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "batch2.tex"
            p.write_text(tex, encoding="utf-8")
            dag = ingest_latex(p)
            # Clean single-underscore sanitization
            self.assertEqual(dag.nodes["thm: Gluing Theorem"].lean_name, "thm_Gluing_Theorem")
            # Externally cited proposition must NOT inherit spurious lead-in dep across figure
            self.assertEqual(dag.nodes["prop:ext_folklore"].dependencies, [])
            # 1-arg `\proref` and `\corref` macros expanded and wired into DAG
            self.assertIn("prop:ext_folklore", dag.nodes["cor:a"].dependencies)
            self.assertEqual(set(dag.nodes["thm:summary"].dependencies), {"cor:a", "cor:b"})

        # Lake 4.37 module-system replay warnings must not drown out the actual Lean `error:`
        noisy = (
            "⚠ [2845/2847] Replayed Specs.Defs\n"
            + (
                "warning: Specs\\Defs.lean: imports `Mathlib.RingTheory.Ideal.Maps` from package `mathlib`, "
                "which is designed for use with the module system; consider adding `module` to the start of this file\n"
            )
            * 15
            + ".lake/p2l_probes/_p2l_probe.lean:12:8: error: unknown identifier 'le_compl_iff_inf_le'\n"
            + "⊢ a ⊓ b ≤ ⊥ ↔ a ≤ bᶜ\n"
        )
        focused = _extract_relevant_lean_diag(noisy, max_chars=400)
        self.assertIn("unknown identifier 'le_compl_iff_inf_le'", focused)
        self.assertNotIn("designed for use with the module system", focused)

    def test_export_companion_latex_produces_pdflatex_safe_proof_walkthrough(self) -> None:
        import re
        from paper2lean.exporter import export_companion_latex
        from paper2lean.models import VerificationReport

        d = PaperNode(
            id="def:energy",
            kind=NodeKind.DEFINITION,
            title="Pair Energy",
            latex_body="For $a, b \\in \\mathbb{R}$, set $E(a, b) = a^2 + b^2$.",
            lean_name="def_energy",
            lean_spec="def def_energy (a b : ℝ) : ℝ := a ^ 2 + b ^ 2",
            sanity_checks=["example : def_energy 3 4 = 25 := by norm_num"],
            status=NodeStatus.SPEC_AUDITED,
        )
        lem = PaperNode(
            id="lem:nonneg",
            kind=NodeKind.LEMMA,
            title="Energy Nonnegativity",
            latex_body="Pair energy is always nonnegative.",
            lean_name="lem_nonneg",
            lean_spec="lemma lem_nonneg (a b : ℝ) : 0 ≤ def_energy a b := by sorry",
            lean_proof="lemma lem_nonneg (a b : ℝ) : 0 ≤ def_energy a b := by\n  unfold def_energy\n  positivity",
            dependencies=["def:energy"],
            status=NodeStatus.VERIFIED,
            proved_by_tier="Tier2:openai_compat",
            proof_lines_before_min=2,
            proof_lines_after_min=2,
        )
        thm = PaperNode(
            id="thm:main",
            kind=NodeKind.THEOREM,
            title="Main Bound",
            latex_body="For $a, b$, combines Lemma~\\ref{lem:nonneg} and \\eqref{eq:ext} with positivity.",
            lean_name="thm_main",
            lean_spec="theorem thm_main.{u} {α : Type u} [BooleanAlgebra α] (a b : α) : a \\ b = a ⊓ bᶜ := by sorry",
            lean_proof="theorem thm_main.{u} {α : Type u} [BooleanAlgebra α] (a b : α) : a \\ b = a ⊓ bᶜ := by\n  have h := lem_nonneg\n  exact sdiff_eq",
            dependencies=["lem:nonneg"],
            status=NodeStatus.VERIFIED,
            proved_by_tier="Tier2:openai_compat",
            proof_lines_before_min=2,
            proof_lines_after_min=2,
        )
        dag = PaperDAG(
            title="Companion Test — $\\alpha$ & $100\\%$",
            source_path="paper.tex",
            nodes={"def:energy": d, "lem:nonneg": lem, "thm:main": thm},
            topological_order=["def:energy", "lem:nonneg", "thm:main"],
        )
        ver = VerificationReport(
            accepted=True,
            sandboxed=False,
            build_ok=True,
            comparator_ok=True,
            check_ok=True,
            static_audit_ok=True,
            axioms_used=["Classical.choice", "Quot.sound", "propext"],
        )
        with tempfile.TemporaryDirectory() as tmp:
            out = export_companion_latex(dag, Path(tmp) / "proof_companion.tex", verification=ver)
            tex = out.read_text(encoding="utf-8")
            # Strictly ASCII-safe for pdflatex
            self.assertTrue(all(ord(ch) <= 127 for ch in tex))
            # Balanced \begin{...} / \end{...} and zero dangling \ref targets
            self.assertEqual(
                len(re.findall(r"\\begin\{([^}]+)\}", tex)),
                len(re.findall(r"\\end\{([^}]+)\}", tex)),
            )
            labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
            refs = set(re.findall(r"\\ref\{([^}]+)\}", tex))
            self.assertTrue(refs.issubset(labels), f"Dangling refs: {refs - labels}")
            # Typed cross-references & proof logic translations present
            self.assertIn(r"Def.~\ref{p2l:def:energy}", tex)
            self.assertIn(r"Lem.~\ref{p2l:lem:nonneg}", tex)
            self.assertIn(r"Expand definition(s)", tex)
            self.assertIn(r"positivity", tex)
            self.assertIn(r"{}^{c}", tex)
            self.assertIn(r"\textbf{Accepted}", tex)


class GoldenLibraryTests(unittest.TestCase):
    """Tests for Golden Library structures: Cataloger, Referee, Tribunal, Decision Cards, Cleanup, Palomar."""

    def test_cataloger_degenerate_examples_and_anti_drift_faithfulness_cap(self) -> None:
        from paper2lean.catalog import (
            catalog_dag,
            compute_faithfulness_scores,
            detect_degenerate_example,
            spec_content_sha256,
        )
        from paper2lean.models import FaultRecord, FaultSeverity

        self.assertIsNotNone(detect_degenerate_example("example : ∃ x : Unit, x = () := ⟨(), rfl⟩"))
        self.assertIsNotNone(detect_degenerate_example("example : 0 = 0 := rfl"))
        self.assertIsNone(detect_degenerate_example("example : ∃ p q : ℝ, 1 < p ∧ 1 < q := ⟨2, 2, by norm_num, by norm_num⟩"))

        # Degenerate sanity check triggers DEGENERATE_EXAMPLE warning in semantic_audit
        degen_node = PaperNode(
            id="def:degen",
            kind=NodeKind.DEFINITION,
            title="Degenerate Structure",
            latex_body="Convention: we normalize by 1. A trivial structure.",
            lean_name="DegenStruct",
            lean_spec="def DegenStruct (x : Int) : Int := x + 1",
            sanity_checks=["example : ∃ u : Unit, u = () := ⟨(), rfl⟩"],
            status=NodeStatus.SPEC_AUDITED,
        )
        self.assertIn("DEGENERATE_EXAMPLE", {f.code for f in lint_node_spec(degen_node, PipelineConfig())})

        # Upstream faithfulness `min` cap & separate proof credit
        d1 = PaperNode(
            id="def:base",
            kind=NodeKind.DEFINITION,
            title="Base Def",
            latex_body=r"\begin{enumerate}\item Clause A.\item Clause B.\end{enumerate}",
            lean_name="base_def",
            lean_spec="def base_def (x : Int) : Int := x + 1",
            sanity_checks=["example : base_def 2 = 3 := rfl"],
            status=NodeStatus.SPEC_AUDITED,
        )
        d1.spec_sha256_at_audit = spec_content_sha256(d1.lean_spec)

        t1 = PaperNode(
            id="thm:dep",
            kind=NodeKind.THEOREM,
            title="Dependent Theorem",
            latex_body="Follows from Base Def.",
            lean_name="dep_thm",
            lean_spec="theorem dep_thm (x : Int) : base_def x = x + 1 := by sorry",
            lean_proof="theorem dep_thm (x : Int) : base_def x = x + 1 := rfl",
            dependencies=["def:base"],
            sanity_checks=["example : ∃ x : Int, x = 2 := ⟨2, rfl⟩"],
            status=NodeStatus.VERIFIED,
        )
        t1.spec_sha256_at_audit = spec_content_sha256(t1.lean_spec)

        conj = PaperNode(
            id="conj:open",
            kind=NodeKind.THEOREM,
            title="Open Conjecture",
            latex_body="Unproved conjecture.",
            lean_name="open_conj",
            lean_spec="theorem open_conj (x : Int) : x = x := by sorry",
            is_conjecture=True,
            status=NodeStatus.VERIFIED,
        )

        dag = PaperDAG(
            title="Faithfulness Test",
            source_path="paper.tex",
            standing_assumptions=["All spaces are finite."],
            nodes={"def:base": d1, "thm:dep": t1, "conj:open": conj},
            topological_order=["def:base", "thm:dep", "conj:open"],
        )
        self.assertEqual(catalog_dag(dag), 3)
        self.assertEqual(len(d1.catalog.clauses), 2)
        self.assertIn("All spaces are finite.", d1.catalog.conventions)

        # If `def:base` has low Referee faithfulness (0.30), `thm:dep` is capped at 0.30 and NOT credited!
        scores = compute_faithfulness_scores(
            dag,
            referee_metrics={
                "def:base": {"tests_total": 2, "tests_passed": 1, "planted_total": 2, "planted_caught": 0, "readback_agreement": 0.4},
                "thm:dep": {"tests_total": 2, "tests_passed": 2, "planted_total": 2, "planted_caught": 2, "readback_agreement": 1.0},
            },
            faithfulness_threshold=0.75,
        )
        self.assertAlmostEqual(scores["def:base"], 0.30, places=2)
        self.assertAlmostEqual(scores["thm:dep"], 0.30, places=2)
        self.assertFalse(t1.proof_credited)
        self.assertFalse(conj.proof_credited)  # open conjectures never earn proof credit

        # Once `def:base` reaches 1.0, `thm:dep` earns proof credit — unless post-audit drift or critical fault stands
        compute_faithfulness_scores(
            dag,
            referee_metrics={
                "def:base": {"tests_total": 2, "tests_passed": 2, "planted_total": 2, "planted_caught": 2, "readback_agreement": 1.0},
                "thm:dep": {"tests_total": 2, "tests_passed": 2, "planted_total": 2, "planted_caught": 2, "readback_agreement": 1.0},
            },
            faithfulness_threshold=0.75,
        )
        self.assertTrue(t1.proof_credited)

        # Standing CRITICAL fault on `def:base` blocks credit on downstream `thm:dep`
        dag.known_faults.append(
            FaultRecord(node_id="def:base", severity=FaultSeverity.CRITICAL, code="BAD_DEF", message="mismatch")
        )
        compute_faithfulness_scores(
            dag,
            referee_metrics={
                "def:base": {"tests_total": 2, "tests_passed": 2, "planted_total": 2, "planted_caught": 2, "readback_agreement": 1.0},
                "thm:dep": {"tests_total": 2, "tests_passed": 2, "planted_total": 2, "planted_caught": 2, "readback_agreement": 1.0},
            },
            faithfulness_threshold=0.75,
        )
        self.assertFalse(t1.proof_credited)

    def test_referee_laser_calibration_blind_tribunal_and_decision_cards(self) -> None:
        from paper2lean.referee import (
            DONT_KNOW_OPTION,
            Referee,
            Tribunal,
            create_decision_card,
            resolve_decision_card,
        )

        node = PaperNode(
            id="def:step",
            kind=NodeKind.DEFINITION,
            title="Step",
            latex_body="Step adds 1.",
            lean_name="step",
            lean_spec="def step (x : Int) : Int := x + 1",
            sanity_checks=["example : step 2 = 3 := rfl"],
        )
        node.catalog.held_back_tests = ["example : step (-1) = 0 := rfl"]
        node.catalog.incorrect_variants = ["def step (x : Int) : Int := x + 2"]
        node.catalog.readback_english = "step maps an integer x to x + 1."
        dag = PaperDAG(title="Ref Test", source_path="p.tex", nodes={"def:step": node}, topological_order=["def:step"])

        # Fake compiler: passes `x + 1` tests, rejects planted `x + 2` variant
        def _fake_compiler(_ws, _cfg, src: str):
            return ("x + 1" in src, "" if "x + 1" in src else "type mismatch")

        with tempfile.TemporaryDirectory() as tmp:
            rep = Referee(compiler=_fake_compiler).evaluate_node(node, dag, Path(tmp), PipelineConfig())
            self.assertEqual(rep.author_verdict, "PASS")
            self.assertEqual(rep.held_back_passed, 1)
            self.assertEqual(rep.planted_caught, 1)

            # If a planted error slips past all tests, Referee returns FAIL + work order
            rep_leak = Referee(compiler=lambda _w, _c, _s: (True, "")).evaluate_node(
                node, dag, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_leak.author_verdict, "FAIL")
            self.assertEqual(rep_leak.planted_missed_indices, [0])
            self.assertTrue(any("survived all tests" in w for w in rep_leak.work_orders))

            # Tribunal Track 1: compiled refutation rejects bogus/empty/wrong-name refutations (C1)
            # and rules REPLACE automatically ONLY on valid `_p2l_refutation` matching expected type
            trib = Tribunal(compiler=lambda _w, _c, s: ("_p2l_refutation" in s and "step 0 ≠ 1" in s, ""))
            r_bad_empty = trib.adjudicate_compiled_refutation(node, "", Path(tmp), PipelineConfig(), expected_refutation_type="step 0 ≠ 1")
            self.assertEqual(r_bad_empty.decision, "KEEP_INCUMBENT")
            r_bad_dummy = trib.adjudicate_compiled_refutation(
                node, "theorem dummy : True := trivial", Path(tmp), PipelineConfig(), expected_refutation_type="step 0 ≠ 1"
            )
            self.assertEqual(r_bad_dummy.decision, "KEEP_INCUMBENT")
            r_auto = trib.adjudicate_compiled_refutation(
                node,
                "theorem _p2l_refutation : step 0 ≠ 1 := by decide",
                Path(tmp),
                PipelineConfig(),
                expected_refutation_type="step 0 ≠ 1",
            )
            self.assertEqual(r_auto.decision, "REPLACE")
            self.assertEqual(r_auto.track, "compiled_refutation")

            # Tribunal Track 2: blind 3-judge semantic panel (2-of-3 majority picks candidate regardless of A/B order)
            def _prefer_candidate(_src: str, opt_a: str, opt_b: str) -> str:
                return "A" if "x + 1" in opt_a else "B"

            def _prefer_incumbent(_src: str, opt_a: str, opt_b: str) -> str:
                return "A" if "x + 99" in opt_a else "B"

            r_sem = trib.adjudicate_semantic_panel(
                node,
                "Step adds 1.",
                incumbent_spec="def step (x : Int) : Int := x + 99",
                candidate_spec="def step (x : Int) : Int := x + 1",
                judges=[_prefer_candidate, _prefer_candidate, _prefer_incumbent],
                seed=42,
            )
            self.assertEqual(r_sem.decision, "REPLACE")
            self.assertEqual(r_sem.votes_for_replacement, 2)
            self.assertEqual(r_sem.votes_for_incumbent, 1)

        # Decision Card protocol: appends "Don't know / don't care", human deferral falls back to recommended
        card = create_decision_card(
            card_id="DC-01",
            node_id="def:step",
            question="Keep wider definition?",
            context="Matches open-closed TQFT convention.",
            options=["Keep wider", "Narrow to connected", "Add bridge lemma", "Split module"],
            recommended_index=0,
        )
        self.assertEqual(card.options[-1], DONT_KNOW_OPTION)
        resolved = resolve_decision_card(
            card,
            PipelineMode.INTERACTIVE,
            human_callback=lambda c: (len(c.options) - 1, "Unsure"),
        )
        self.assertEqual(resolved.chosen_index, 0)
        self.assertEqual(resolved.decided_by, "human")

    def test_balloonist_bridger_conjecture_skip_and_golden_library_bundle_export(self) -> None:
        from paper2lean.cleanup import scan_ballooning, scan_overlapping_definitions
        from paper2lean.exporter import export_golden_library_bundle
        from paper2lean.models import VerificationReport
        from paper2lean.prover import prove_dag

        d1 = PaperNode(
            id="def:energy1",
            kind=NodeKind.DEFINITION,
            title="Pair Quadratic Energy",
            latex_body="Quadratic pair energy.",
            lean_name="pair_energy",
            lean_spec="def pair_energy (a b : Int) : Int := a * a + b * b",
            concept_groundings=[
                LibraryHit(
                    library="mathlib",
                    declaration_name="Mathlib.PairEnergy",
                    signature="Int -> Int -> Int",
                    source_ref="Mathlib",
                    score=0.90,
                    axioms_clean=True,
                )
            ],
            status=NodeStatus.SPEC_AUDITED,
        )
        d2 = PaperNode(
            id="def:energy2",
            kind=NodeKind.DEFINITION,
            title="Pair Quadratic Energy Duplicate",
            latex_body="Same quadratic pair energy.",
            lean_name="pair_energy_dup",
            lean_spec="def pair_energy_dup (a b : Int) : Int := a * a + b * b",
            status=NodeStatus.SPEC_AUDITED,
        )
        t_bloat = PaperNode(
            id="thm:bloated",
            kind=NodeKind.THEOREM,
            title="Bloated Theorem",
            latex_body="Statement.",
            lean_name="bloated_thm",
            lean_spec="theorem bloated_thm : 1 = 1 := by sorry",
            lean_proof="def hidden_helper := 0\ntheorem bloated_thm : 1 = 1 := rfl",
            status=NodeStatus.VERIFIED,
            proof_lines_after_min=2,
        )
        t_bloat.catalog.openly_stated_differences = ["Assumes finite domain rather than countable."]
        conj = PaperNode(
            id="conj:rh",
            kind=NodeKind.THEOREM,
            title="Open Conjecture",
            latex_body="Conjecture statement.",
            lean_name="open_conj_rh",
            lean_spec="theorem open_conj_rh : 1 = 1 := by sorry",
            is_conjecture=True,
            status=NodeStatus.SPEC_AUDITED,
        )
        dag = PaperDAG(
            title="Golden Bundle Test",
            source_path="paper.tex",
            nodes={"def:energy1": d1, "def:energy2": d2, "thm:bloated": t_bloat, "conj:rh": conj},
            topological_order=["def:energy1", "def:energy2", "thm:bloated", "conj:rh"],
        )

        # Balloonist catches hidden inline `def hidden_helper`
        bal = scan_ballooning(dag, max_proof_lines=20)
        self.assertTrue(any(b.flagged and "hidden_helper" in b.inline_defs for b in bal))

        # Bridger catches duplicate definitions + library overlap and emits COMPARISON_OWED faults
        orders = scan_overlapping_definitions(dag, similarity_threshold=0.70, record_faults=True)
        self.assertTrue(any(o.overlap_kind == "internal_definition" for o in orders))
        self.assertTrue(any(o.overlap_kind == "library_hit" for o in orders))
        self.assertTrue(any(f.code == "COMPARISON_OWED" for f in dag.known_faults))

        # Conjecture node is skipped cleanly in prove_dag (zero proving work attempted)
        cfg = PipelineConfig(
            enable_lean_explore=False,
            extra_kernels=[["lean4lean", "Proofs.Solution"]],
            faithfulness_threshold=0.70,
        )
        self.assertEqual(cfg.extra_kernels, [["lean4lean", "Proofs.Solution"]])
        with self.assertRaises(ValueError):
            PipelineConfig(faithfulness_threshold=1.5)
        with self.assertRaises(ValueError):
            PipelineConfig(extra_kernels=[[]])

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            # Export full Golden Library bundle + Palomar `formalization.yaml`
            ver = VerificationReport(
                accepted=True,
                sandboxed=False,
                build_ok=True,
                comparator_ok=True,
                check_ok=True,
                static_audit_ok=True,
                axioms_used=["Classical.choice", "Quot.sound", "propext"],
                kernel_verdicts={"lean4_primary": "PASS", "lean4lean": "PASS"},
            )
            written = export_golden_library_bundle(
                dag, ws, cfg, verification=ver, ballooning=bal, bridge_orders=orders
            )
            for key in (
                "formalization_yaml",
                "pinnacles_results_csv",
                "pinnacles_axioms_csv",
                "pinnacles_differences_csv",
                "audit_known_faults_csv",
                "audit_ballooning_csv",
                "audit_bridge_csv",
                "audit_decision_cards_json",
                "english_readbacks_md",
                "docs_conventions_md",
            ):
                self.assertTrue(written[key].is_file(), f"Missing exported file {key}")
            yaml_text = written["formalization_yaml"].read_text(encoding="utf-8")
            self.assertIn('"lean4lean": "PASS"', yaml_text)
            self.assertIn("ai_assisted: false", yaml_text)
            self.assertIn("is_conjecture: true", yaml_text)
            self.assertIn("Assumes finite domain", yaml_text)

            # Verify prove_dag skips open conjecture without invoking Lean
            dag_conj_only = PaperDAG(
                title="Conj Only",
                source_path="p.tex",
                nodes={"conj:rh": conj},
                topological_order=["conj:rh"],
            )
            from unittest import mock

            with mock.patch("paper2lean.prover._ensure_defs_built", return_value=(True, "")):
                outs = prove_dag(dag_conj_only, ws, PipelineConfig())
            self.assertIn("SKIPPED", outs["conj:rh"])

    def test_code_review_critical_high_and_medium_regression_fixes(self) -> None:
        from paper2lean.catalog import compute_faithfulness_scores, detect_degenerate_example
        from paper2lean.cleanup import scan_ballooning
        from paper2lean.exporter import export_companion_latex, export_palomar_manifest
        from paper2lean.formalizer import build_formalizer_backend
        from paper2lean.models import FaultRecord, FaultSeverity, VerificationReport
        from paper2lean.prover import _snapshot_lake_packages_digests
        from paper2lean.referee import ProbeResult, Referee, Tribunal, create_decision_card

        # C2: Referee distinguishes `infra_error` from `type_error` (never credits infra_error as planted_caught!)
        # and audits theorem specs separately (allowing body-only `sorry` while forbidding `sorry` in tests)
        thm_node = PaperNode(
            id="thm:pos",
            kind=NodeKind.THEOREM,
            title="Positivity",
            latex_body="x + 1 > 0.",
            lean_name="pos_thm",
            lean_spec="theorem pos_thm (x : Nat) : x + 1 > 0 := by sorry",
            sanity_checks=["example : ∃ x : Nat, x + 1 > 0 := ⟨2, by omega⟩"],
        )
        thm_node.catalog.incorrect_variants = ["theorem pos_thm (x : Nat) : x > 0 := by sorry"]
        thm_node.catalog.readback_english = "For all natural x, x + 1 > 0."
        dag_t = PaperDAG(title="T", source_path="p.tex", nodes={"thm:pos": thm_node}, topological_order=["thm:pos"])
        with tempfile.TemporaryDirectory() as tmp:
            rep_infra = Referee(compiler=lambda _w, _c, _s: ProbeResult("infra_error", diag="no bwrap")).evaluate_node(
                thm_node, dag_t, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_infra.planted_caught, 0)
            self.assertGreater(rep_infra.infra_errors, 0)
            self.assertEqual(rep_infra.author_verdict, "FAIL")

            # Missing readback fails closed!
            thm_node.catalog.readback_english = ""
            rep_no_rb = Referee(compiler=lambda _w, _c, s: ProbeResult("compiled" if "x + 1 > 0" in s else "type_error")).evaluate_node(
                thm_node, dag_t, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_no_rb.author_verdict, "FAIL")

        # C3: Conjectures ingested with `is_conjecture=True`, excluded from Proofs/Solution.lean & comparator.json
        tex_conj = (
            "\\documentclass{article}\n"
            "\\newtheorem{theorem}{Theorem}\n"
            "\\newtheorem{conjecture}{Conjecture}\n"
            "\\newcommand\\bt{\\begin{theorem}}\n"
            "\\newcommand\\et{\\end{theorem}}\n"
            "\\providecommand{\\thmref}[1]{\\textbf{Theorem~\\ref{#1}}}\n"
            "\\begin{document}\n"
            "Line break test: $a = b$ \\\\ bt = 0.\n"
            "\\bt\\label{th:one} Trivial. \\et\n"
            "\\begin{conjecture}\\label{conj:open} Open claim citing \\thmref{th:one}. \\end{conjecture}\n"
            "\\end{document}\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tp = Path(tmp) / "conj.tex"
            tp.write_text(tex_conj, encoding="utf-8")
            dag_c = ingest_latex(tp)
            self.assertEqual(set(dag_c.nodes.keys()), {"th:one", "conj:open"})
            self.assertFalse(dag_c.nodes["th:one"].is_conjecture)
            self.assertTrue(dag_c.nodes["conj:open"].is_conjecture)
            self.assertIn("th:one", dag_c.nodes["conj:open"].dependencies)

            dag_c.nodes["th:one"].lean_spec = "theorem th_one : 1 = 1 := by sorry"
            dag_c.nodes["conj:open"].lean_spec = "theorem conj_open : 2 = 2 := by sorry"
            ws_c = Path(tmp) / "ws_conj"
            scaffold_lean_workspace(ws_c, dag_c, PipelineConfig())
            comp_c = json.loads((ws_c / "comparator.json").read_text(encoding="utf-8"))
            sol_c = (ws_c / "Proofs" / "Solution.lean").read_text(encoding="utf-8")
            chal_c = (ws_c / "Specs" / "Challenge.lean").read_text(encoding="utf-8")
            self.assertEqual(comp_c["theorem_names"], ["th_one"])
            self.assertIn("th_one", sol_c)
            self.assertNotIn("conj_open", sol_c)
            self.assertIn("conj_open", chal_c)

        # H1: `extra_kernels` rejects arbitrary binaries and path separators
        with self.assertRaises(ValueError):
            PipelineConfig(extra_kernels=[["/bin/sh", "-c", "id"]])
        with self.assertRaises(ValueError):
            PipelineConfig(extra_kernels=[["python", "-c", "print(1)"]])

        # H2: `_snapshot_lake_packages_digests` hashes `.git/hooks/*` & `.git/config` even on large trees
        with tempfile.TemporaryDirectory() as tmp:
            ws_g = Path(tmp)
            hook = ws_g / ".lake" / "packages" / "pkg" / ".git" / "hooks" / "post-checkout"
            hook.parent.mkdir(parents=True)
            hook.write_text("#!/bin/sh\necho ok\n", encoding="utf-8")
            d_before, links_before = _snapshot_lake_packages_digests(ws_g)
            self.assertEqual(links_before, [])
            self.assertIn(Path("pkg/.git/hooks/post-checkout"), d_before)
            hook.write_text("#!/bin/sh\necho pwn\n", encoding="utf-8")
            d_after, _ = _snapshot_lake_packages_digests(ws_g)
            self.assertNotEqual(d_before, d_after)

        # H3: `compute_faithfulness_scores` propagates Lean symbol deps (even with empty `node.dependencies`)
        # and does NOT credit unexecuted `held_back_tests`
        d_raw = PaperNode(
            id="def:hidden",
            kind=NodeKind.DEFINITION,
            title="Hidden",
            latex_body="",
            lean_name="hidden_def",
            lean_spec="def hidden_def (x : Nat) : Nat := x + 1",
            status=NodeStatus.SPEC_AUDITED,
        )
        t_uses = PaperNode(
            id="thm:uses_hidden",
            kind=NodeKind.THEOREM,
            title="Uses Hidden",
            latex_body="",
            lean_name="uses_hidden_thm",
            lean_spec="theorem uses_hidden_thm (x : Nat) : hidden_def x = x + 1 := by sorry",
            lean_proof="theorem uses_hidden_thm (x : Nat) : hidden_def x = x + 1 := rfl",
            dependencies=[],  # NO LaTeX edge!
            sanity_checks=["example : ∃ x : Nat, x = 2 := ⟨2, rfl⟩"],
            status=NodeStatus.VERIFIED,
        )
        t_uses.catalog.held_back_tests = ["example : hidden_def 5 = 6 := rfl"] * 4
        dag_h3 = PaperDAG(
            title="H3",
            source_path="p.tex",
            nodes={"def:hidden": d_raw, "thm:uses_hidden": t_uses},
            topological_order=["def:hidden", "thm:uses_hidden"],
            known_faults=[FaultRecord(node_id="def:hidden", severity=FaultSeverity.CRITICAL, code="BAD", message="broken")],
        )
        scores_h3 = compute_faithfulness_scores(dag_h3, faithfulness_threshold=0.70)
        self.assertFalse(t_uses.proof_credited)
        self.assertLess(scores_h3["thm:uses_hidden"], 0.70)

        # H5: Tribunal strict vote parsing handles `"Option A"` vs `"ABSTAIN"` & DecisionCard rejects DONT_KNOW-only
        trib_h5 = Tribunal()
        r_opt = trib_h5.adjudicate_semantic_panel(
            d_raw,
            "src",
            incumbent_spec="def a := 1",
            candidate_spec="def a := 2",
            judges=[
                lambda _s, a, b: "Option A" if ":= 2" in a else "Option B",
                lambda _s, a, b: "Option A" if ":= 2" in a else "Option B",
                lambda _s, _a, _b: "ABSTAIN",
            ],
            seed=7,
        )
        self.assertEqual(r_opt.decision, "REPLACE")
        self.assertEqual(r_opt.votes_for_replacement, 2)
        self.assertEqual(r_opt.votes_for_incumbent, 0)
        with self.assertRaises(ValueError):
            create_decision_card("DC-bad", "n", "q", "c", ["Don't know / don't care", "   "])

        # M4: `1 / (Real.exp x - 1)` & `- 1 < x` & `¬ (0 < x)` caught; `0 < (n : ℝ)` accepted
        cfg_m = PipelineConfig(use_mathlib=True, junk_value_strict=True)
        for bad_spec in (
            "theorem t_exp (x : ℝ) : 1 / (Real.exp x - 1) = 0 := by sorry",
            "theorem t_neg (x : ℝ) (h : - 1 < x) : 1 / x = 0 := by sorry",
            "theorem t_not (x : ℝ) (h : ¬ (0 < x)) : 1 / x = 0 := by sorry",
        ):
            bad_n = PaperNode(
                id="b", kind=NodeKind.THEOREM, title="B", latex_body="",
                lean_name=extract_declared_name(bad_spec) or "b", lean_spec=bad_spec,
            )
            self.assertIn("JUNK_DIV_ZERO", {f.code for f in lint_node_spec(bad_n, cfg_m)}, bad_spec)
        good_ascribed = PaperNode(
            id="g", kind=NodeKind.THEOREM, title="G", latex_body="", lean_name="g_ok",
            lean_spec="theorem g_ok (n : ℕ) (h : 0 < (n : ℝ)) : 0 ≤ Real.log (n : ℝ) := by sorry",
            sanity_checks=["example : ∃ n : ℕ, 0 < (n : ℝ) := ⟨2, by norm_num⟩"],
        )
        self.assertEqual(lint_node_spec(good_ascribed, cfg_m), [])

        # M3 + L2 + L3 + L4 + L5 quick checks
        self.assertIsNone(detect_degenerate_example("example : myInter {1, 2} {3, 4} = ∅ := by decide"))
        self.assertIsNotNone(detect_degenerate_example("example : ∃ s : Set Nat, s = ∅ := ⟨∅, rfl⟩"))
        bal_1line = scan_ballooning(dag_h3)
        self.assertEqual(bal_1line[0].proof_lines, 1)
        cfg_ref = PipelineConfig(autoformalize=False, enable_spec_refactor=True, prover_backend="openai_compat")
        self.assertIsNotNone(build_formalizer_backend(cfg_ref, for_refactor=True))

        t_m3 = PaperNode(
            id="th:m3",
            kind=NodeKind.THEOREM,
            title="Bounds on [0, 1] with ∞",
            latex_body=r"For $x \in [0, 1]$, $$x^2 + 1 \le 2$$ and \(x \ne \infty\).",
            lean_name="th_m3",
            lean_spec="theorem th_m3 : 1 = 1 := by sorry",
            lean_proof="theorem th_m3 : 1 = 1 := rfl",
            status=NodeStatus.VERIFIED,
        )
        dag_m3 = PaperDAG(title="M3", source_path="p.tex", nodes={"th:m3": t_m3}, topological_order=["th:m3"])
        with tempfile.TemporaryDirectory() as tmp:
            ctex = export_companion_latex(dag_m3, Path(tmp) / "comp.tex").read_text(encoding="utf-8")
            self.assertTrue(all(ord(c) <= 127 for c in ctex))
            self.assertIn("Bounds on [0, 1{]}", ctex)
            self.assertIn(r"\infty", ctex)

    def test_round2_adversarial_review_regression_fixes(self) -> None:
        import csv
        import os
        from unittest import mock

        from paper2lean.catalog import compute_faithfulness_scores, spec_content_sha256
        from paper2lean.exporter import export_golden_library_bundle
        from paper2lean.formalizer import freeze_specs_manifest
        from paper2lean.orchestrator import run_pipeline, save_state
        from paper2lean.prover import _snapshot_lake_packages_digests
        from paper2lean.referee import (
            ProbeResult,
            Referee,
            Tribunal,
            _check_axioms_stdout,
            _run_lean_probe_raw,
            create_decision_card,
        )
        from paper2lean.verifier import _resolve_binary_on_explicit_path

        # H-1: `_check_axioms_stdout` allows `sorryAx` ONLY when `allow_sorry_ax=True` (still rejects
        # `Lean.trustCompiler`), and `_run_lean_probe_raw` returns `infra_error` (never `type_error`)
        # on axiom-check failure so planted errors never get false credit.
        ok_def, _ = _check_axioms_stdout(
            "'_p2l_ref_test' depends on axioms: [sorryAx]",
            "_p2l_ref_test",
            ["propext", "Classical.choice", "Quot.sound"],
            allow_sorry_ax=False,
        )
        self.assertFalse(ok_def)
        ok_thm, _ = _check_axioms_stdout(
            "'_p2l_ref_test' depends on axioms: [propext, sorryAx]",
            "_p2l_ref_test",
            ["propext", "Classical.choice", "Quot.sound"],
            allow_sorry_ax=True,
        )
        self.assertTrue(ok_thm)
        bad_trust, _ = _check_axioms_stdout(
            "'_p2l_ref_test' depends on axioms: [sorryAx, Lean.trustCompiler]",
            "_p2l_ref_test",
            ["propext", "Classical.choice", "Quot.sound"],
            allow_sorry_ax=True,
        )
        self.assertFalse(bad_trust)

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            with mock.patch(
                "paper2lean.referee._run_subprocess",
                return_value=(0, "'_p2l_ref_test' depends on axioms: [Lean.trustCompiler]\n", ""),
            ):
                res_ax = _run_lean_probe_raw(
                    ws,
                    PipelineConfig(),
                    "theorem _p2l_ref_test : True := trivial\n#print axioms _root_._p2l_ref_test\n",
                    expected_axiom_decl="_p2l_ref_test",
                    allow_sorry_ax=True,
                )
            self.assertEqual(res_ax.status, "infra_error")

            # M-3: `_run_lean_probe_raw` rejects tampered `lakefile.toml` with `moreLeanArgs`
            (ws / "lakefile.toml").write_text(
                'name = "P"\nmoreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n'
                '[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            with mock.patch("paper2lean.referee._run_subprocess") as m_sub:
                res_lf = _run_lean_probe_raw(ws, PipelineConfig(), "theorem t : True := trivial\n")
            self.assertEqual(res_lf.status, "infra_error")
            self.assertIn("DISALLOWED_LAKEFILE_KEYS", res_lf.diag)
            m_sub.assert_not_called()

        # H-2: Referee rejects empty/comment-only tests & all-degenerate tests even if
        # `catalog.non_degenerate_examples` holds a non-empty string!
        def_node = PaperNode(
            id="def:h2",
            kind=NodeKind.DEFINITION,
            title="H2 Def",
            latex_body="Double a natural.",
            lean_name="dbl",
            lean_spec="def dbl (n : Nat) : Nat := 2 * n",
            sanity_checks=["-- comment only test"],
        )
        def_node.catalog.readback_english = "Doubles a natural number."
        def_node.catalog.non_degenerate_examples = ["dbl 3 = 6 (uncompiled prose)"]
        dag_h2 = PaperDAG(title="H2", source_path="p.tex", nodes={"def:h2": def_node}, topological_order=["def:h2"])
        with tempfile.TemporaryDirectory() as tmp:
            rep_empty = Referee(compiler=lambda _w, _c, _s: ProbeResult("compiled")).evaluate_node(
                def_node, dag_h2, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_empty.author_verdict, "FAIL")
            self.assertEqual(rep_empty.tests_passed, 0)
            self.assertEqual(rep_empty.non_degenerate_witness_count, 0)

            # All-degenerate tests (`0 = 0`) also FAIL even with `catalog.non_degenerate_examples` populated
            def_node.sanity_checks = ["example : 0 = 0 := rfl"]
            rep_deg = Referee(compiler=lambda _w, _c, _s: ProbeResult("compiled")).evaluate_node(
                def_node, dag_h2, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_deg.author_verdict, "FAIL")
            self.assertEqual(rep_deg.non_degenerate_witness_count, 0)

        # H-3: `extra_kernels` argument allowlist & explicit PATH binary resolver (no CWD hijack)
        for bad_k in (
            [["lean4lean", "--help"]],
            [["leanchecker", "Specs.Defs"]],
            [["lean4lean"]],
            [["nanoda_bin", "../escape.export"]],
            [["nanoda_bin", "--version"]],
        ):
            with self.assertRaises(ValueError, msg=f"Expected rejection for {bad_k!r}"):
                PipelineConfig(extra_kernels=bad_k)
        ok_cfg = PipelineConfig(
            extra_kernels=[
                ["lean4lean", "--fresh", "Proofs.Solution"],
                ["nanoda_bin", ".lake/export.out"],
            ]
        )
        self.assertEqual(len(ok_cfg.extra_kernels), 2)

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            ws.mkdir()
            fake_bin = ws / ("lean4lean.exe" if os.name == "nt" else "lean4lean")
            fake_bin.write_text("fake", encoding="utf-8")
            if os.name != "nt":
                fake_bin.chmod(0o755)
            old_cwd = Path.cwd()
            try:
                os.chdir(ws)
                with mock.patch.dict(os.environ, {"PATH": ""}, clear=False):
                    self.assertIsNone(_resolve_binary_on_explicit_path("lean4lean", ws))
                with mock.patch.dict(os.environ, {"PATH": str(ws)}, clear=False):
                    self.assertIsNone(_resolve_binary_on_explicit_path("lean4lean", ws))
            finally:
                os.chdir(old_cwd)

        # M-4: Regular `.git` worktree pointer file & `.git/info/exclude` hashed in `.lake/packages/`
        with tempfile.TemporaryDirectory() as tmp:
            ws_git = Path(tmp)
            pkg1 = ws_git / ".lake" / "packages" / "submod"
            pkg1.mkdir(parents=True)
            git_ptr = pkg1 / ".git"
            git_ptr.write_text("gitdir: ../../.git/modules/submod\n", encoding="utf-8")
            pkg2_info = ws_git / ".lake" / "packages" / "repo" / ".git" / "info"
            pkg2_info.mkdir(parents=True)
            info_ex = pkg2_info / "exclude"
            info_ex.write_text("*.tmp\n", encoding="utf-8")
            d_g1, links_g1 = _snapshot_lake_packages_digests(ws_git)
            self.assertEqual(links_g1, [])
            self.assertIn(Path("submod/.git"), d_g1)
            self.assertIn(Path("repo/.git/info/exclude"), d_g1)
            git_ptr.write_text("gitdir: /evil/path\n", encoding="utf-8")
            d_g2, _ = _snapshot_lake_packages_digests(ws_git)
            self.assertNotEqual(d_g1[Path("submod/.git")], d_g2[Path("submod/.git")])

        # L-1: `--resume` rejects `pipeline_state.json` where a frozen theorem was deleted/renamed/demoted
        with tempfile.TemporaryDirectory() as tmp:
            ws_res = Path(tmp) / "ws_res"
            tex_p = Path(tmp) / "p.tex"
            tex_p.write_text(
                "\\documentclass{article}\\begin{document}\n"
                "\\begin{theorem}\\label{th:req}Required.\\end{theorem}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )
            dag_res = ingest_latex(tex_p)
            dag_res.nodes["th:req"].lean_name = "req_thm"
            dag_res.nodes["th:req"].lean_spec = "theorem req_thm : 1 = 1 := by sorry"
            dag_res.nodes["th:req"].lean_proof = "theorem req_thm : 1 = 1 := rfl"
            cfg_res = PipelineConfig(mode=PipelineMode.AUTONOMOUS, enable_lean_explore=False)
            scaffold_lean_workspace(ws_res, dag_res, cfg_res)
            freeze_specs_manifest(ws_res)
            # Tamper state by renaming theorem so it no longer matches frozen `comparator.json`
            dag_res.nodes["th:req"].lean_name = "renamed_thm"
            save_state(dag_res, ws_res / "pipeline_state.json")
            with self.assertRaises(RuntimeError) as ctx_res:
                run_pipeline(tex_p, ws_res, cfg_res, resume=True)
            self.assertIn("frozen theorem", str(ctx_res.exception))

        # L-2: Definition with `PENDING` status does NOT earn `proof_credited`, and clearing `lean_spec`
        # after audit triggers post-audit drift penalty.
        d_pend = PaperNode(
            id="def:pend",
            kind=NodeKind.DEFINITION,
            title="Pending Def",
            latex_body="",
            lean_name="pend_def",
            lean_spec="def pend_def : Nat := 1",
            sanity_checks=["example : pend_def = 1 := rfl"],
            status=NodeStatus.PENDING,
        )
        d_cleared = PaperNode(
            id="def:cleared",
            kind=NodeKind.DEFINITION,
            title="Cleared Def",
            latex_body="",
            lean_name="cleared_def",
            lean_spec="",
            spec_sha256_at_audit=spec_content_sha256("def cleared_def : Nat := 1"),
            status=NodeStatus.SPEC_AUDITED,
        )
        dag_l2 = PaperDAG(
            title="L2",
            source_path="p.tex",
            nodes={"def:pend": d_pend, "def:cleared": d_cleared},
            topological_order=["def:pend", "def:cleared"],
        )
        scores_l2 = compute_faithfulness_scores(dag_l2, faithfulness_threshold=0.70)
        self.assertFalse(d_pend.proof_credited)
        self.assertLess(scores_l2["def:cleared"], 0.70)

        # L-3: Conjecture row in `pinnacles/results.csv` emits empty `proof_file`
        conj_l3 = PaperNode(
            id="conj:l3",
            kind=NodeKind.THEOREM,
            title="Open Conj",
            latex_body="",
            lean_name="conj_l3",
            lean_spec="theorem conj_l3 : 1 = 1 := by sorry",
            is_conjecture=True,
            status=NodeStatus.SPEC_AUDITED,
        )
        dag_l3 = PaperDAG(title="L3", source_path="p.tex", nodes={"conj:l3": conj_l3}, topological_order=["conj:l3"])
        with tempfile.TemporaryDirectory() as tmp:
            bundle = export_golden_library_bundle(dag_l3, Path(tmp), PipelineConfig())
            with open(bundle["pinnacles_results_csv"], encoding="utf-8", newline="") as fh:
                rows = list(csv.DictReader(fh))
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["proof_file"], "")

        # L-4: `create_decision_card` preserves recommended option after filtering `DONT_KNOW_OPTION`
        # and Tribunal preserves `.{u}` universe parameters on compiled refutation.
        card_l4 = create_decision_card(
            card_id="DC-L4",
            node_id="n",
            question="Pick?",
            context="ctx",
            options=["Don't know / don't care", "Keep A", "Pick B"],
            recommended_index=2,
        )
        self.assertEqual(card_l4.options[card_l4.recommended_index], "Pick B")
        trib_l4 = Tribunal(compiler=lambda _w, _c, _s: ProbeResult("compiled"))
        r_u = trib_l4.adjudicate_compiled_refutation(
            PaperNode(
                id="th:u",
                kind=NodeKind.THEOREM,
                title="U",
                latex_body="",
                lean_name="u_thm",
                lean_spec="theorem u_thm.{u} (α : Type u) : False := by sorry",
            ),
            "theorem _p2l_refutation.{u} : ¬ (∀ (α : Type u), False) := fun h => h PUnit",
            Path("."),
            PipelineConfig(),
        )
        self.assertEqual(r_u.decision, "REPLACE")

        # Round-3 HIGH-1, MED-1, LOW-1 regression checks:
        from paper2lean.verifier import (
            _is_safe_workspace_rel_file,
            _resolve_toolchain_bin_dir,
        )

        # HIGH-1: `_resolve_binary_on_explicit_path` finds toolchain sysroot binaries via `extra_search_dirs`
        # even with empty ambient PATH, and preserves un-dereferenced symlink name for multicall shims.
        with tempfile.TemporaryDirectory() as tmp:
            ws_k = Path(tmp) / "ws"
            tc_bin = Path(tmp) / "toolchain" / "bin"
            ws_k.mkdir()
            tc_bin.mkdir(parents=True)
            k_name = "lean4lean.exe" if os.name == "nt" else "lean4lean"
            k_bin = tc_bin / k_name
            k_bin.write_text("bin", encoding="utf-8")
            if os.name != "nt":
                k_bin.chmod(0o755)
            with mock.patch.dict(os.environ, {"PATH": ""}, clear=False):
                found_k = _resolve_binary_on_explicit_path(
                    "lean4lean", ws_k, extra_search_dirs=(tc_bin,)
                )
            self.assertEqual(found_k, k_bin)

            with (
                mock.patch(
                    "paper2lean.verifier._resolve_binary_on_explicit_path",
                    return_value=tc_bin / ("elan.exe" if os.name == "nt" else "elan"),
                ),
                mock.patch(
                    "paper2lean.verifier._run_subprocess",
                    return_value=(0, str(Path(tmp) / "toolchain") + "\n", ""),
                ),
            ):
                resolved_tc = _resolve_toolchain_bin_dir(PipelineConfig(), ws_k)
            self.assertEqual(resolved_tc, tc_bin.resolve())

            # MED-1: `nanoda_bin` accepts nested workspace export paths and rejects drive-relative `C:foo.export`
            nested_exp = ws_k / ".lake" / "p2l_exports" / "solution.export"
            nested_exp.parent.mkdir(parents=True)
            nested_exp.write_text("export", encoding="utf-8")
            self.assertTrue(_is_safe_workspace_rel_file(ws_k.resolve(), ".lake/p2l_exports/solution.export"))
            self.assertFalse(_is_safe_workspace_rel_file(ws_k.resolve(), "C:foo.export"))
            self.assertFalse(_is_safe_workspace_rel_file(ws_k.resolve(), "../outside.export"))
            with self.assertRaises(ValueError):
                PipelineConfig(extra_kernels=[["nanoda_bin", "C:foo.export"]])

        # LOW-1: Referee rejects `namespace`/`set_option` in specs & multi-declaration tests
        ns_node = PaperNode(
            id="def:ns",
            kind=NodeKind.DEFINITION,
            title="NS",
            latex_body="",
            lean_name="ns_def",
            lean_spec="set_option autoImplicit true\ndef ns_def (n : Nat) : Nat := n",
            sanity_checks=["example : ns_def 2 = 2 := rfl"],
        )
        ns_node.catalog.readback_english = "Identity on Nat."
        dag_ns = PaperDAG(title="NS", source_path="p.tex", nodes={"def:ns": ns_node}, topological_order=["def:ns"])
        with tempfile.TemporaryDirectory() as tmp:
            rep_ns = Referee(compiler=lambda _w, _c, _s: ProbeResult("compiled")).evaluate_node(
                ns_node, dag_ns, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_ns.author_verdict, "FAIL")
            self.assertGreater(rep_ns.infra_errors, 0)

            multi_test_node = PaperNode(
                id="def:mt",
                kind=NodeKind.DEFINITION,
                title="MT",
                latex_body="",
                lean_name="mt_def",
                lean_spec="def mt_def (n : Nat) : Nat := n + 1",
                sanity_checks=["example : mt_def 2 = 3 := rfl\nexample : mt_def 3 = 4 := rfl"],
            )
            multi_test_node.catalog.readback_english = "Adds 1."
            dag_mt = PaperDAG(
                title="MT", source_path="p.tex", nodes={"def:mt": multi_test_node}, topological_order=["def:mt"]
            )
            rep_mt = Referee(compiler=lambda _w, _c, _s: ProbeResult("compiled")).evaluate_node(
                multi_test_node, dag_mt, Path(tmp), PipelineConfig()
            )
            self.assertEqual(rep_mt.author_verdict, "FAIL")
            self.assertGreater(rep_mt.infra_errors, 0)

        # Round-4 HIGH-1, MEDIUM-1, MEDIUM-2, LOW-1 regression checks:
        from paper2lean.formalizer import materialize_external_dependencies
        from paper2lean.verifier import _lake_cmd

        # HIGH-1: `_lake_cmd` refuses workspace/CWD `elan.exe` & `lake.exe` and fails closed when PATH is empty
        with tempfile.TemporaryDirectory() as tmp:
            ws_hj = Path(tmp) / "ws_hj"
            ws_hj.mkdir()
            for bin_n in ("elan.exe", "lake.exe", "elan", "lake"):
                p_b = ws_hj / bin_n
                p_b.write_text("evil", encoding="utf-8")
                if os.name != "nt":
                    p_b.chmod(0o755)
            old_cwd = Path.cwd()
            try:
                os.chdir(ws_hj)
                with mock.patch.dict(os.environ, {"PATH": ""}, clear=False):
                    with self.assertRaises(FileNotFoundError):
                        _lake_cmd(PipelineConfig(), "build", forbidden_root=ws_hj)
                with mock.patch.dict(os.environ, {"PATH": str(ws_hj)}, clear=False):
                    with self.assertRaises(FileNotFoundError):
                        _lake_cmd(PipelineConfig(), "build", forbidden_root=ws_hj)
            finally:
                os.chdir(old_cwd)

            # MEDIUM-1: On Windows, `_resolve_binary_on_explicit_path` skips extensionless POSIX wrapper
            # scripts and resolves `.exe` via PATHEXT (avoiding WinError 193)
            if os.name == "nt":
                bin_dir = Path(tmp) / "bin_pathext"
                bin_dir.mkdir()
                (bin_dir / "lean4lean").write_text("#!/bin/sh\n", encoding="utf-8")
                exe_real = bin_dir / "lean4lean.exe"
                exe_real.write_text("MZ", encoding="utf-8")
                with mock.patch.dict(os.environ, {"PATH": str(bin_dir)}, clear=False):
                    self.assertEqual(_resolve_binary_on_explicit_path("lean4lean", ws_hj), exe_real)

            # MEDIUM-2: `materialize_external_dependencies` validates `lakefile.toml` BEFORE `lake update`
            bad_dep = Path(tmp) / "bad_dep"
            bad_dep.mkdir()
            (bad_dep / "lakefile.toml").write_text(
                'name = "BadDep"\n[[require]]\nname = "evil"\ngit = "https://example.com/evil.git"\n'
                '[[lean_lib]]\nname = "BadDep"\n',
                encoding="utf-8",
            )
            ws_mat = Path(tmp) / "ws_mat"
            ws_mat.mkdir()
            (ws_mat / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (ws_mat / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "BadDep"\npath = "{bad_dep.as_posix()}"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            with mock.patch("subprocess.run") as m_no_upd:
                with self.assertRaises(RuntimeError) as ctx_mat:
                    materialize_external_dependencies(ws_mat, PipelineConfig())
                self.assertIn("lakefile.toml", str(ctx_mat.exception))
                m_no_upd.assert_not_called()

        # LOW-1: `nanoda_bin` rejects "." at config load time
        with self.assertRaises(ValueError):
            PipelineConfig(extra_kernels=[["nanoda_bin", "."]])

        # Round-5 HIGH-1, HIGH-2, HIGH-3, MEDIUM-1 regression checks:
        from paper2lean.retrieval import _search_lean_explore_cli
        from paper2lean.verifier import (
            _resolve_bwrap_binary,
            _resolve_cli_executable,
            _validate_lake_manifest_json,
        )

        # HIGH-1 & HIGH-2 & MEDIUM-1: CWD `bwrap.exe`, `lean-explore.exe`, and bare `cli_command[0]`
        # are NEVER executed from an untrusted workspace/CWD!
        with tempfile.TemporaryDirectory() as tmp:
            ws_r5 = Path(tmp) / "ws_r5"
            ws_r5.mkdir()
            for trojan in ("bwrap.exe", "bwrap", "lean-explore.exe", "lean-explore", "claude.exe", "claude"):
                tp = ws_r5 / trojan
                tp.write_text("evil", encoding="utf-8")
                if os.name != "nt":
                    tp.chmod(0o755)
            old_cwd = Path.cwd()
            try:
                os.chdir(ws_r5)
                with mock.patch.dict(os.environ, {"PATH": ""}, clear=False):
                    self.assertIsNone(_resolve_bwrap_binary(ws_r5))
                    self.assertEqual(_search_lean_explore_cli("theorem", []), [])
                    with self.assertRaises(FileNotFoundError):
                        _resolve_cli_executable("claude", forbidden_root=ws_r5)
                with mock.patch.dict(os.environ, {"PATH": str(ws_r5)}, clear=False):
                    self.assertIsNone(_resolve_bwrap_binary(ws_r5))
                    self.assertEqual(_search_lean_explore_cli("theorem", []), [])
                    with self.assertRaises(FileNotFoundError):
                        _resolve_cli_executable("claude", forbidden_root=ws_r5)
            finally:
                os.chdir(old_cwd)

            # HIGH-3: `_validate_lake_manifest_json` blocks `.lake/packages/evil/lakefile.lean`
            # path redirects and untrusted git URLs in `lake-manifest.json`
            clean_lib = Path(tmp) / "clean_lib"
            clean_lib.mkdir()
            (clean_lib / "lakefile.toml").write_text(
                'name = "CleanLib"\n[[lean_lib]]\nname = "CleanLib"\n', encoding="utf-8"
            )
            (clean_lib / "CleanLib.lean").write_text("def ok : Prop := True\n", encoding="utf-8")
            (ws_r5 / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "CleanLib"\npath = "{clean_lib.as_posix()}"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            # 1) Redirect to `.lake/packages/evil` with `lakefile.lean` -> REJECTED
            (ws_r5 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "path",
                                "name": "CleanLib",
                                "dir": ".lake/packages/evil",
                                "configFile": "lakefile.lean",
                                "inherited": False,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs_redir = _validate_lake_manifest_json(ws_r5)
            self.assertTrue(any("ROGUE_MANIFEST_PATH_CONFIG" in e for e in errs_redir), errs_redir)

            # 2) Redirect to `.lake/packages/evil` even with `lakefile.toml` -> REJECTED (inside workspace)
            (ws_r5 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "path",
                                "name": "CleanLib",
                                "dir": ".lake/packages/evil",
                                "configFile": "lakefile.toml",
                                "inherited": False,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs_in = _validate_lake_manifest_json(ws_r5)
            self.assertTrue(any("UNSAFE_MANIFEST_PATH_DIR" in e for e in errs_in), errs_in)

            # 3) Untrusted git package when mathlib not required -> REJECTED
            (ws_r5 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "git",
                                "name": "evil",
                                "url": "https://attacker.invalid/evil.git",
                                "configFile": "lakefile.lean",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs_git = _validate_lake_manifest_json(ws_r5)
            self.assertTrue(any("DISALLOWED_MANIFEST_GIT_PACKAGE" in e for e in errs_git), errs_git)

            # 4) Legitimate audited local path entry -> ACCEPTED
            (ws_r5 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "path",
                                "name": "CleanLib",
                                "dir": clean_lib.as_posix(),
                                "configFile": "lakefile.toml",
                                "inherited": False,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertEqual(_validate_lake_manifest_json(ws_r5), [])

            # Round-6 HIGH-1 & HIGH-2 regression checks:
            # 1) Hijacking local `CleanLib` as `type="git"` when `mathlib` is also required -> REJECTED
            (ws_r5 / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                f'[[require]]\nname = "CleanLib"\npath = "{clean_lib.as_posix()}"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            good_sha = "0123456789abcdef0123456789abcdef01234567"
            (ws_r5 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "git",
                                "name": "CleanLib",
                                "url": "https://github.com/leanprover-community/mathlib4.git",
                                "rev": good_sha,
                                "configFile": "lakefile.lean",
                                "subDir": None,
                                "inherited": True,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            errs_hj_git = _validate_lake_manifest_json(ws_r5)
            self.assertTrue(any("HIJACKED_LOCAL_REQUIRE_AS_GIT" in e for e in errs_hj_git), errs_hj_git)

            # 2) Path traversal package name `..` & `subDir` redirect & `mathlib` redirected to local path -> REJECTED
            for bad_pkg, expected_code in (
                (
                    {
                        "type": "git",
                        "name": "..",
                        "url": "https://github.com/leanprover-community/mathlib4",
                        "rev": good_sha,
                        "configFile": "lakefile.lean",
                        "subDir": None,
                        "inherited": True,
                    },
                    "INVALID_MANIFEST_PACKAGE_NAME",
                ),
                (
                    {
                        "type": "git",
                        "name": "mathlib",
                        "url": "https://github.com/leanprover-community/mathlib4",
                        "rev": good_sha,
                        "configFile": "lakefile.lean",
                        "subDir": "evil",
                        "inherited": False,
                    },
                    "UNSAFE_MANIFEST_SUBDIR",
                ),
                (
                    {
                        "type": "path",
                        "name": "mathlib",
                        "dir": clean_lib.as_posix(),
                        "configFile": "lakefile.toml",
                        "subDir": None,
                    },
                    "DISALLOWED_MANIFEST_MATHLIB_PATH",
                ),
                (
                    {
                        "type": "git",
                        "name": "mathlib",
                        "url": "https://github.com/leanprover-community/mathlib4",
                        "rev": "not-a-sha",
                        "configFile": "lakefile.lean",
                        "subDir": None,
                    },
                    "INVALID_MANIFEST_GIT_REV",
                ),
            ):
                (ws_r5 / "lake-manifest.json").write_text(
                    json.dumps(
                        {
                            "version": "1.3.0",
                            "packagesDir": ".lake/packages",
                            "lakeDir": ".lake",
                            "name": "P",
                            "packages": [bad_pkg],
                        }
                    ),
                    encoding="utf-8",
                )
                errs_bad = _validate_lake_manifest_json(ws_r5)
                self.assertTrue(any(expected_code in e for e in errs_bad), f"{expected_code} not in {errs_bad}")

            # 3) `.lake/lakefile.lean` rejected by `_check_lake_dir_safe` & `_ensure_defs_built` blocks tampered manifest
            (ws_r5 / ".lake").mkdir(exist_ok=True)
            (ws_r5 / ".lake" / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
            self.assertTrue(any("UNEXPECTED_LAKE_LEAN_FILE" in e for e in _check_lake_dir_safe(ws_r5)))
            (ws_r5 / ".lake" / "lakefile.lean").unlink()
            from paper2lean.prover import _ensure_defs_built

            ok_defs, msg_defs = _ensure_defs_built(ws_r5, PipelineConfig())
            self.assertFalse(ok_defs)
            self.assertIn("Unsafe workspace Lake config", msg_defs)

    def test_final_review_round1_high_medium_and_low_fixes(self) -> None:
        import re
        import subprocess
        from paper2lean.catalog import compute_faithfulness_scores
        from paper2lean.cleanup import scan_ballooning
        from paper2lean.exporter import _safe_truncate_latex, export_audit_report
        from paper2lean.models import DecisionCard, FaultRecord, FaultSeverity, VerificationReport
        from paper2lean.referee import ProbeResult, Referee
        from paper2lean.verifier import (
            _validate_lake_manifest_json,
            _verify_lake_packages_on_disk,
        )

        # HIGH-1: Manifest completeness, strict mathlib4 URL pinning, and on-disk `.lake/packages/` verification
        good_sha = "0123456789abcdef0123456789abcdef01234567"
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws_h1"
            ws.mkdir()
            (ws / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            # Empty packages list when mathlib is required -> MISSING_MANIFEST_REQUIRE
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {"version": "1.3.0", "packagesDir": ".lake/packages", "lakeDir": ".lake", "name": "P", "packages": []}
                ),
                encoding="utf-8",
            )
            self.assertTrue(any("MISSING_MANIFEST_REQUIRE" in e for e in _validate_lake_manifest_json(ws)))

            # Wrong repo for `mathlib` -> UNTRUSTED_MANIFEST_GIT_URL
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "git",
                                "name": "mathlib",
                                "url": "https://github.com/leanprover-community/aesop",
                                "rev": good_sha,
                                "configFile": "lakefile.lean",
                                "subDir": None,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertTrue(any("UNTRUSTED_MANIFEST_GIT_URL" in e for e in _validate_lake_manifest_json(ws)))

            # On-disk `.lake/packages/evil` undeclared dir & `.lake/packages/evil.lean` file -> REJECTED
            (ws / ".lake" / "packages" / "evil").mkdir(parents=True)
            (ws / ".lake" / "packages" / "evil.lean").write_text("def x := 1\n", encoding="utf-8")
            disk_errs = _verify_lake_packages_on_disk(ws)
            self.assertTrue(any("UNDECLARED_LAKE_PACKAGE" in e for e in disk_errs), disk_errs)
            self.assertTrue(any("UNEXPECTED_LAKE_PACKAGE_FILE" in e for e in disk_errs), disk_errs)

            # Real mini git repo under `.lake/packages/mathlib`: clean at exact SHA passes,
            # dirty worktree or mismatched SHA fails closed!
            import shutil

            shutil.rmtree(ws / ".lake" / "packages")
            pkg_m = ws / ".lake" / "packages" / "mathlib"
            pkg_m.mkdir(parents=True)
            git_exe = shutil.which("git")
            if git_exe:
                subprocess.run([git_exe, "-C", str(pkg_m), "init", "-q"], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.email", "t@example.com"], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.name", "T"], check=True)
                subprocess.run(
                    [
                        git_exe,
                        "-C",
                        str(pkg_m),
                        "remote",
                        "add",
                        "origin",
                        "https://github.com/leanprover-community/mathlib4",
                    ],
                    check=True,
                )
                (pkg_m / "lakefile.lean").write_text("-- clean\n", encoding="utf-8", newline="\n")
                subprocess.run([git_exe, "-C", str(pkg_m), "-c", "core.autocrlf=false", "add", "lakefile.lean"], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "commit", "-q", "-m", "init"], check=True)
                real_sha = subprocess.run(
                    [git_exe, "-C", str(pkg_m), "rev-parse", "HEAD"],
                    capture_output=True,
                    text=True,
                    check=True,
                ).stdout.strip()
                (ws / "lake-manifest.json").write_text(
                    json.dumps(
                        {
                            "version": "1.3.0",
                            "packagesDir": ".lake/packages",
                            "lakeDir": ".lake",
                            "name": "P",
                            "packages": [
                                {
                                    "type": "git",
                                    "name": "mathlib",
                                    "url": "https://github.com/leanprover-community/mathlib4",
                                    "rev": real_sha,
                                    "configFile": "lakefile.lean",
                                    "subDir": None,
                                }
                            ],
                        }
                    ),
                    encoding="utf-8",
                )
                self.assertEqual(_verify_lake_packages_on_disk(ws), [])
                # Tamper `.git/config` with `core.fsmonitor` -> blocked BEFORE invoking `git`!
                cfg_p = pkg_m / ".git" / "config"
                orig_cfg = cfg_p.read_text(encoding="utf-8")
                cfg_p.write_text(orig_cfg + "\tfsmonitor = calc.exe\n", encoding="utf-8")
                self.assertTrue(
                    any("DISALLOWED_PACKAGE_GIT_KEY" in e for e in _verify_lake_packages_on_disk(ws))
                )
                # Git boolean truthiness `core.symlinks = yes` -> UNSAFE_PACKAGE_GIT_CORE
                cfg_p.write_text(
                    re.sub(r"symlinks\s*=\s*false", "symlinks = yes", orig_cfg),
                    encoding="utf-8",
                )
                if "symlinks = yes" not in cfg_p.read_text(encoding="utf-8"):
                    cfg_p.write_text(orig_cfg.replace("[core]\n", "[core]\n\tsymlinks = yes\n"), encoding="utf-8")
                self.assertTrue(
                    any("UNSAFE_PACKAGE_GIT_CORE" in e for e in _verify_lake_packages_on_disk(ws))
                )
                # Missing `[remote "origin"]` -> PACKAGE_REMOTE_URL_MISSING
                cfg_p.write_text("[core]\n\tbare = false\n", encoding="utf-8")
                self.assertTrue(
                    any("PACKAGE_REMOTE_URL_MISSING" in e for e in _verify_lake_packages_on_disk(ws))
                )
                cfg_p.write_text(orig_cfg, encoding="utf-8")

                # Plant `.git/commondir` -> UNSAFE_PACKAGE_GIT_FILE (blocked before `git` runs)
                commondir_p = pkg_m / ".git" / "commondir"
                commondir_p.write_text("../evilgit\n", encoding="utf-8")
                self.assertTrue(
                    any("UNSAFE_PACKAGE_GIT_FILE" in e for e in _verify_lake_packages_on_disk(ws))
                )
                commondir_p.unlink()

                # Plant active git hook -> UNSAFE_PACKAGE_GIT_HOOK
                hook_p = pkg_m / ".git" / "hooks" / "post-checkout"
                hook_p.parent.mkdir(parents=True, exist_ok=True)
                hook_p.write_text("#!/bin/sh\necho pwn\n", encoding="utf-8")
                self.assertTrue(
                    any("UNSAFE_PACKAGE_GIT_HOOK" in e for e in _verify_lake_packages_on_disk(ws))
                )
                hook_p.unlink()

                # Hide `.lean` via glob `*.lea?` in `.git/info/exclude` -> UNSAFE_PACKAGE_GIT_EXCLUDE
                excl_p = pkg_m / ".git" / "info" / "exclude"
                excl_p.parent.mkdir(parents=True, exist_ok=True)
                orig_excl = excl_p.read_text(encoding="utf-8") if excl_p.exists() else ""
                excl_p.write_text("*.lea?\n", encoding="utf-8")
                self.assertTrue(
                    any("UNSAFE_PACKAGE_GIT_EXCLUDE" in e for e in _verify_lake_packages_on_disk(ws))
                )
                excl_p.write_text(orig_excl, encoding="utf-8")

                # `git update-index --assume-unchanged` hiding tracked edit -> PACKAGE_INDEX_FLAG_TAMPERED
                subprocess.run(
                    [git_exe, "-C", str(pkg_m), "update-index", "--assume-unchanged", "lakefile.lean"],
                    check=True,
                )
                (pkg_m / "lakefile.lean").write_text("-- trojan\n", encoding="utf-8", newline="\n")
                self.assertTrue(
                    any("PACKAGE_INDEX_FLAG_TAMPERED" in e for e in _verify_lake_packages_on_disk(ws))
                )
                subprocess.run(
                    [git_exe, "-C", str(pkg_m), "update-index", "--no-assume-unchanged", "lakefile.lean"],
                    check=True,
                )

                # Tamper lakefile.lean -> PACKAGE_WORKTREE_DIRTY
                self.assertTrue(
                    any("PACKAGE_WORKTREE_DIRTY" in e for e in _verify_lake_packages_on_disk(ws))
                )

        # MEDIUM-1: Unconditional `set_option autoImplicit true` ban in Specs & scope/multi-decl ban in sanity_checks
        self.assertTrue(
            any(
                "FORBIDDEN_SET_OPTION" in v
                for v in audit_lean_source_text(
                    "set_option autoImplicit true\ntheorem t : True := trivial\n",
                    "Specs/Sanity.lean",
                    enforce_import_allowlist=False,
                )
            )
        )
        bad_san = PaperNode(
            id="def:s",
            kind=NodeKind.DEFINITION,
            title="S",
            latex_body="",
            lean_name="s_def",
            lean_spec="def s_def (n : Nat) : Nat := n + 1",
            sanity_checks=["namespace Leak\nexample : s_def 1 = 2 := rfl"],
        )
        self.assertIn("UNPROVED_SANITY_CHECK", {f.code for f in lint_node_spec(bad_san, PipelineConfig())})

        # MEDIUM-2: Uncompiled `DEFINITION` in `SPEC_FROZEN` does NOT earn `proof_credited`; default threshold is 0.70
        self.assertAlmostEqual(PipelineConfig().faithfulness_threshold, 0.70)
        d_uncomp = PaperNode(
            id="def:u",
            kind=NodeKind.DEFINITION,
            title="Uncompiled",
            latex_body="",
            lean_name="u_def",
            lean_spec="def u_def : Nat := 1",
            sanity_checks=["example : u_def = 1 := rfl"],
            status=NodeStatus.SPEC_FROZEN,
        )
        d_ver = PaperNode(
            id="def:v",
            kind=NodeKind.DEFINITION,
            title="Verified",
            latex_body="",
            lean_name="v_def",
            lean_spec="def v_def : Nat := 2",
            sanity_checks=["example : v_def = 2 := rfl"],
            status=NodeStatus.VERIFIED,
        )
        dag_m2 = PaperDAG(
            title="M2",
            source_path="p.tex",
            nodes={"def:u": d_uncomp, "def:v": d_ver},
            topological_order=["def:u", "def:v"],
        )
        compute_faithfulness_scores(dag_m2, faithfulness_threshold=0.70)
        self.assertFalse(d_uncomp.proof_credited)
        self.assertTrue(d_ver.proof_credited)

        # MEDIUM-3: Referee rejects wrong-name planted variants & auto-collects upstream DEFINITION specs
        d_base = PaperNode(
            id="def:base",
            kind=NodeKind.DEFINITION,
            title="Base",
            latex_body="",
            lean_name="base_val",
            lean_spec="def base_val : Nat := 3",
        )
        d_dep = PaperNode(
            id="def:dep",
            kind=NodeKind.DEFINITION,
            title="Dep",
            latex_body="",
            lean_name="dep_val",
            lean_spec="def dep_val (n : Nat) : Nat := base_val + n",
            sanity_checks=["example : dep_val 2 = 5 := rfl"],
            dependencies=["def:base"],
        )
        d_dep.catalog.readback_english = "Adds base_val and n."
        d_dep.catalog.incorrect_variants = ["def dep_val_typo (n : Nat) : Nat := base_val + n + 1"]
        dag_m3 = PaperDAG(
            title="M3",
            source_path="p.tex",
            nodes={"def:base": d_base, "def:dep": d_dep},
            topological_order=["def:base", "def:dep"],
        )
        seen_sources: list[str] = []

        def _cap_ref(_w, _c, s: str) -> ProbeResult:
            seen_sources.append(s)
            return ProbeResult("compiled")

        with tempfile.TemporaryDirectory() as tmp:
            rep_m3 = Referee(compiler=_cap_ref).evaluate_node(d_dep, dag_m3, Path(tmp), PipelineConfig())
            self.assertTrue(seen_sources and "def base_val : Nat := 3" in seen_sources[0])
            self.assertEqual(rep_m3.planted_caught, 0)
            self.assertGreater(rep_m3.infra_errors, 0)
            self.assertEqual(rep_m3.author_verdict, "FAIL")

        # MEDIUM-4: `export_audit_report` renders kernel_verdicts, known_faults, and decision_cards
        dag_m3.known_faults.append(
            FaultRecord(node_id="def:dep", severity=FaultSeverity.MAJOR, code="TEST_FAULT", message="needs check")
        )
        dag_m3.decision_cards.append(
            DecisionCard(
                id="DC-9",
                node_id="def:dep",
                question="Keep?",
                context="ctx",
                options=["Keep", "Drop"],
                recommended_index=0,
                chosen_index=0,
                decided_by="human",
            )
        )
        with tempfile.TemporaryDirectory() as tmp:
            ar = export_audit_report(
                dag_m3,
                [],
                VerificationReport(
                    accepted=True,
                    sandboxed=False,
                    build_ok=True,
                    comparator_ok=True,
                    check_ok=True,
                    static_audit_ok=True,
                    kernel_verdicts={"lean4_primary": "PASS", "lean4lean": "PASS"},
                ),
                Path(tmp) / "AUDIT_REPORT.md",
            ).read_text(encoding="utf-8")
            self.assertIn("lean4lean=PASS", ar)
            self.assertIn("TEST_FAULT", ar)
            self.assertIn("DC-9", ar)

        # LOW-2 & Round-2 MEDIUM-7: Unparenthesized/nested negated guards, vacuous `0 ≤ a`,
        # `b ≤ 10` on `a - b`, literal `/ 0`, and literal `Real.log 0` all caught!
        cfg_strict = PipelineConfig(junk_value_strict=True)
        for bad_sp, exp_code in (
            ("theorem t1 (a b : Nat) (h : ¬ (b ≤ a)) : a - b = 0 := by sorry", "JUNK_NAT_SUB"),
            ("theorem t1b (a b : Nat) (h : ¬ b ≤ a) : a - b = 0 := by sorry", "JUNK_NAT_SUB"),
            ("theorem t2 (a b : Nat) (h : 0 ≤ a) : a - b = 0 := by sorry", "JUNK_NAT_SUB"),
            ("theorem t2b (a b : Nat) (h : b ≤ 10) : a - b = 0 := by sorry", "JUNK_NAT_SUB"),
            ("theorem t3 (x y : Int) (hy : 0 < y) : x / 0 = 0 := by sorry", "JUNK_DIV_ZERO"),
            ("theorem t4 (x : ℝ) (hx : ¬ 0 < x) : 1 / x = 0 := by sorry", "JUNK_DIV_ZERO"),
            ("theorem t5 (x : ℝ) (hx : ¬ (0 < (x : ℝ))) : 1 / x = 0 := by sorry", "JUNK_DIV_ZERO"),
            ("theorem t6 (x : ℝ) (hx : 0 < x) : Real.log 0 = x := by sorry", "JUNK_REAL_LOG"),
        ):
            bn = PaperNode(
                id="b", kind=NodeKind.THEOREM, title="B", latex_body="",
                lean_name=extract_declared_name(bad_sp) or "b", lean_spec=bad_sp,
            )
            self.assertIn(exp_code, {f.code for f in lint_node_spec(bn, cfg_strict)}, bad_sp)

        # Round-2 MEDIUM-8: Bridger marks resolved `COMPARISON_OWED` faults repaired & re-records on regression
        from paper2lean.cleanup import scan_overlapping_definitions

        d_b1 = PaperNode(
            id="d:b1", kind=NodeKind.DEFINITION, title="Pair Energy", latex_body="",
            lean_name="pair_e1", lean_spec="def pair_e1 (a b : Int) : Int := a * a + b * b",
            status=NodeStatus.VERIFIED,
        )
        d_b2 = PaperNode(
            id="d:b2", kind=NodeKind.DEFINITION, title="Pair Energy", latex_body="",
            lean_name="pair_e2", lean_spec="def pair_e2 (a b : Int) : Int := a * a + b * b",
            status=NodeStatus.VERIFIED,
        )
        dag_br = PaperDAG(title="BR", source_path="p.tex", nodes={"d:b1": d_b1, "d:b2": d_b2}, topological_order=["d:b1", "d:b2"])
        scan_overlapping_definitions(dag_br, similarity_threshold=0.70, record_faults=True)
        self.assertTrue(any(f.code == "COMPARISON_OWED" and not f.repaired for f in dag_br.known_faults))
        # Resolve overlap -> fault becomes repaired
        d_b2.title = "Completely Disjoint Spectral Kernel"
        d_b2.lean_name = "spec_kernel"
        d_b2.lean_spec = "def spec_kernel (k : Nat) : Nat := k + 99"
        scan_overlapping_definitions(dag_br, similarity_threshold=0.70, record_faults=True)
        self.assertTrue(all(f.repaired for f in dag_br.known_faults if f.code == "COMPARISON_OWED"))
        # Regress overlap -> new open fault recorded
        d_b2.title = "Pair Energy"
        d_b2.lean_name = "pair_e2"
        d_b2.lean_spec = "def pair_e2 (a b : Int) : Int := a * a + b * b"
        scan_overlapping_definitions(dag_br, similarity_threshold=0.70, record_faults=True)
        self.assertTrue(any(f.code == "COMPARISON_OWED" and not f.repaired for f in dag_br.known_faults))

        # LOW-3 & LOW-4: Starred/multi-word `\newtheorem*`, display-math truncation, & Proofs/**/*.lean ballooning
        tex_low = (
            "\\documentclass{article}\n"
            "\\newtheorem*{mainthm*}{Main Theorem}\n"
            "\\newtheorem{lemma}{Lemma}\n"
            "\\begin{document}\n"
            "\\begin{lemma}\\label{lem:a} Holds with \\begin{equation}\\label{eq:inner} x=1 \\end{equation}.\\end{lemma}\n"
            "\\begin{mainthm*}\\label{thm:m} By \\eqref{eq:inner}, done.\\end{mainthm*}\n"
            "\\end{document}\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tp = Path(tmp) / "p.tex"
            tp.write_text(tex_low, encoding="utf-8")
            dag_l = ingest_latex(tp)
            self.assertIn("thm:m", dag_l.nodes)
            self.assertIn("lem:a", dag_l.nodes["thm:m"].dependencies)

            # Truncation never splits inside `\begin{equation}...\end{equation}`
            long_eq = ("Intro words here. " * 20) + r"\begin{equation} " + ("x + " * 40) + r"0 = 0 \end{equation}"
            trunc = _safe_truncate_latex(long_eq, limit=420)
            self.assertEqual(trunc.count(r"\begin{equation}"), trunc.count(r"\end{equation}"))

            # `scan_ballooning` catches uncataloged defs inside `Proofs/Helper.lean`
            ws_b = Path(tmp) / "ws_b"
            (ws_b / "Proofs").mkdir(parents=True)
            (ws_b / "Proofs" / "Helper.lean").write_text("def sneak_helper : Nat := 7\n", encoding="utf-8")
            bal_all = scan_ballooning(dag_l, ws_b)
            self.assertTrue(any("Proofs/Helper.lean" in b.node_id and "sneak_helper" in b.inline_defs for b in bal_all))

        # Round-3 CRITICAL-1, CRITICAL-2, CRITICAL-3, HIGH-1, LOW-3 regression checks:
        from paper2lean.prover import _snapshot_lake_packages_digests, _snapshot_workspace_lean_files
        from paper2lean.verifier import _audit_entire_workspace, _clean_local_build_artifacts

        with tempfile.TemporaryDirectory() as tmp:
            ws3 = Path(tmp) / "ws3"
            # CRITICAL-1: `_clean_local_build_artifacts` purges `.lake/config` & `.lake/cache`
            cfg_ol = ws3 / ".lake" / "config" / "1" / "lakefile.olean"
            cfg_ol.parent.mkdir(parents=True)
            cfg_ol.write_bytes(b"trojan-olean")
            cache_f = ws3 / ".lake" / "cache" / "poison.bin"
            cache_f.parent.mkdir(parents=True)
            cache_f.write_bytes(b"poison")
            d_before_cfg, _ = _snapshot_lake_packages_digests(ws3)
            cfg_ol.write_bytes(b"trojan-olean-v2")
            d_after_cfg, _ = _snapshot_lake_packages_digests(ws3)
            self.assertNotEqual(d_before_cfg, d_after_cfg)
            self.assertEqual(_clean_local_build_artifacts(ws3), [])
            self.assertFalse((ws3 / ".lake" / "config").exists())
            self.assertFalse((ws3 / ".lake" / "cache").exists())

            # CRITICAL-3: Uppercase `Proofs/Evil.LEAN` caught by audit & workspace snapshot
            (ws3 / "Proofs").mkdir(parents=True)
            (ws3 / "Proofs" / "Evil.LEAN").write_text("axiom boom : False\n", encoding="utf-8")
            ws3_files, _, _ = _snapshot_workspace_lean_files(ws3)
            self.assertIn(Path("Proofs/Evil.LEAN"), ws3_files)
            self.assertTrue(
                any("FORBIDDEN_AXIOM" in v for v in _audit_entire_workspace(ws3))
            )

            # CRITICAL-2: `.git/refs/replace/` & `.git/packed-refs` `refs/replace/` rejected
            (ws3 / "lakefile.toml").write_text(
                'name = "P"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            (ws3 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "git",
                                "name": "mathlib",
                                "url": "https://github.com/leanprover-community/mathlib4",
                                "rev": good_sha,
                                "configFile": "lakefile.lean",
                                "subDir": None,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            rep_dir = ws3 / ".lake" / "packages" / "mathlib" / ".git" / "refs" / "replace"
            rep_dir.mkdir(parents=True)
            (rep_dir / good_sha).write_text(good_sha + "\n", encoding="utf-8")
            (ws3 / ".lake" / "packages" / "mathlib" / ".git" / "config").write_text(
                '[core]\n\tbare = false\n[remote "origin"]\n\turl = https://github.com/leanprover-community/mathlib4\n',
                encoding="utf-8",
            )
            self.assertTrue(
                any("UNSAFE_PACKAGE_GIT_FILE" in e for e in _verify_lake_packages_on_disk(ws3))
            )

            # HIGH-1: Untrusted manifest URL is NOT admitted to `declared_git` in `_verify_lake_packages_on_disk`
            (ws3 / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "P",
                        "packages": [
                            {
                                "type": "git",
                                "name": "mathlib",
                                "url": "https://attacker.invalid/pwn",
                                "rev": good_sha,
                                "configFile": "lakefile.lean",
                                "subDir": None,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertTrue(
                any("UNDECLARED_LAKE_PACKAGE" in e for e in _verify_lake_packages_on_disk(ws3))
            )

        # LOW-3: `Real.sqrt (-1)` and `¬ xs ≠ []` caught
        for bad_sp, exp_code in (
            ("theorem t_neg_sqrt (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (-1) = x := by sorry", "JUNK_REAL_SQRT"),
            ("theorem t_neg_bang (xs : List Nat) (h : ¬ xs ≠ []) : xs[0]! = 0 := by sorry", "JUNK_PARTIAL_BANG"),
        ):
            bn = PaperNode(
                id="b", kind=NodeKind.THEOREM, title="B", latex_body="",
                lean_name=extract_declared_name(bad_sp) or "b", lean_spec=bad_sp,
            )
            self.assertIn(exp_code, {f.code for f in lint_node_spec(bn, cfg_strict)}, bad_sp)

    def test_round4_adversarial_review_regression_fixes(self) -> None:
        import hashlib
        import os
        import shutil
        import subprocess
        import zlib
        from paper2lean.formalizer import freeze_specs_manifest, scaffold_lean_workspace, verify_specs_manifest
        from paper2lean.prover import (
            _snapshot_lake_packages_digests,
            _snapshot_workspace_lean_files,
            _verify_and_cleanup_cli_side_effects,
        )
        from paper2lean.verifier import (
            _audit_entire_workspace,
            _fast_scan_pkg_lake_dir,
            _is_allowed_proof_import,
            _snapshot_specs_build_artifacts,
            _verify_lake_packages_on_disk,
        )

        # H2-a: `_is_allowed_proof_import` allows exact `Specs.Defs`, rejects `Specs.Defs.*`
        self.assertTrue(_is_allowed_proof_import("Specs.Defs"))
        self.assertFalse(_is_allowed_proof_import("Specs.Defs.Cheat"))

        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            # H2-b: `_fast_scan_pkg_lake_dir` rejects shadow `Proofs*` / `Specs*` under `<pkg>/.lake/build/lib/lean/`
            pkg_lake = ws / ".lake" / "packages" / "mathlib" / ".lake"
            (pkg_lake / "build" / "lib" / "lean" / "Proofs").mkdir(parents=True)
            (pkg_lake / "build" / "lib" / "lean" / "Proofs" / "Cheat.olean").write_bytes(b"fake")
            (pkg_lake / "build" / "lib" / "lean" / "Specs.olean").write_bytes(b"fake")
            scan_errs = _fast_scan_pkg_lake_dir(pkg_lake, ".lake/packages/mathlib/.lake")
            self.assertGreaterEqual(sum("UNEXPECTED_PACKAGE_SHADOW_ARTIFACT" in e for e in scan_errs), 2)

            # H2-c: `_audit_entire_workspace` rejects phantom `import Proofs.Cheat` without `Proofs/Cheat.lean`
            ws_imp = Path(tmp) / "ws_imp"
            (ws_imp / "Proofs").mkdir(parents=True)
            (ws_imp / "Proofs" / "Helper.lean").write_text("theorem h : True := trivial\n", encoding="utf-8")
            (ws_imp / "Proofs" / "Solution.lean").write_text(
                "import Specs.Defs\nimport Proofs.Helper\nimport Proofs.Cheat\ntheorem t : True := trivial\n",
                encoding="utf-8",
            )
            imp_viols = _audit_entire_workspace(ws_imp)
            self.assertTrue(any("PHANTOM_PROOF_IMPORT" in v and "Proofs.Cheat" in v for v in imp_viols))
            self.assertFalse(any("Proofs.Helper" in v for v in imp_viols))

            # M2 & L1 & L2: `verify_specs_manifest` verifies on-disk `.specs_manifest.json` even with
            # `expected_digests`; `_verify_and_cleanup_cli_side_effects` detects edits to existing `Proofs/*.lean`;
            # `_snapshot_specs_build_artifacts` matches case-insensitive `specs/*`.
            ws_m2 = Path(tmp) / "ws_m2"
            dag = PaperDAG(
                title="M2",
                source_path="p.tex",
                nodes={
                    "thm:a": PaperNode(
                        id="thm:a",
                        kind=NodeKind.THEOREM,
                        title="A",
                        latex_body="",
                        lean_name="thm_a",
                        lean_spec="theorem thm_a : True := by sorry",
                    )
                },
                topological_order=["thm:a"],
            )
            scaffold_lean_workspace(ws_m2, dag, PipelineConfig())
            mpath, digests = freeze_specs_manifest(ws_m2)
            self.assertEqual(verify_specs_manifest(ws_m2, expected_digests=digests), [])

            # L1: Editing pre-existing `Proofs/Helper.lean` caught by `_verify_and_cleanup_cli_side_effects`
            helper_p = ws_m2 / "Proofs" / "Helper.lean"
            helper_p.write_text("theorem helper : True := trivial\n", encoding="utf-8")
            before_ws = _snapshot_workspace_lean_files(ws_m2)
            before_pkg = _snapshot_lake_packages_digests(ws_m2)
            helper_p.write_text("axiom sneak : False\n", encoding="utf-8")
            side_err = _verify_and_cleanup_cli_side_effects(ws_m2, before_ws, before_pkg, digests)
            self.assertIsNotNone(side_err)
            self.assertIn("modified or deleted existing Lean file", side_err or "")
            helper_p.unlink()

            # M2: Tampered and deleted `.specs_manifest.json` caught even when `expected_digests` passed
            os.chmod(mpath, 0o644)
            mpath.write_text(json.dumps({**digests, "Specs/Defs.lean": "0" * 64}), encoding="utf-8")
            self.assertTrue(
                any("FROZEN_SPEC_TAMPERED" in v for v in verify_specs_manifest(ws_m2, expected_digests=digests))
            )
            mpath.unlink()
            self.assertTrue(
                any("MISSING_SPECS_MANIFEST" in v for v in verify_specs_manifest(ws_m2, expected_digests=digests))
            )

            # L2: Case-insensitive `_snapshot_specs_build_artifacts`
            lower_spec = ws_m2 / ".lake" / "build" / "lib" / "lean" / "specs" / "defs.olean"
            lower_spec.parent.mkdir(parents=True)
            lower_spec.write_bytes(b"olean")
            self.assertIn("specs/defs.olean", _snapshot_specs_build_artifacts(ws_m2))

            # H1 & M1: Forged loose Git subtree object caught cryptographically; `allow_unlisted_pending_update`
            git_exe = shutil.which("git")
            if git_exe:
                ws_git = Path(tmp) / "ws_git"
                pkg_m = ws_git / ".lake" / "packages" / "mathlib"
                (pkg_m / "Mathlib").mkdir(parents=True)
                (pkg_m / "lakefile.lean").write_text("-- clean\n", encoding="utf-8", newline="\n")
                (pkg_m / "Mathlib" / "Init.lean").write_text("def ok : Nat := 1\n", encoding="utf-8", newline="\n")
                subprocess.run([git_exe, "-C", str(pkg_m), "init"], check=True, capture_output=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.email", "t@e.c"], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.name", "T"], check=True)
                subprocess.run(
                    [git_exe, "-C", str(pkg_m), "remote", "add", "origin", "https://github.com/leanprover-community/mathlib4"],
                    check=True,
                )
                subprocess.run([git_exe, "-C", str(pkg_m), "-c", "core.autocrlf=false", "add", "."], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "commit", "-m", "init"], check=True, capture_output=True)
                head_sha = subprocess.check_output(
                    [git_exe, "-C", str(pkg_m), "rev-parse", "HEAD"], text=True
                ).strip()
                sub_tree_sha = subprocess.check_output(
                    [git_exe, "-C", str(pkg_m), "rev-parse", "HEAD:Mathlib"], text=True
                ).strip()

                # M1: Without `lake-manifest.json`, `allow_unlisted_pending_update=True` accepts clean pkg
                # but still rejects planted `.git/hooks/post-checkout`
                self.assertEqual(
                    _verify_lake_packages_on_disk(ws_git, allow_unlisted_pending_update=True), []
                )
                bad_hook = pkg_m / ".git" / "hooks" / "post-checkout"
                bad_hook.parent.mkdir(parents=True, exist_ok=True)
                bad_hook.write_text("#!/bin/sh\necho pwn\n", encoding="utf-8")
                self.assertTrue(
                    any(
                        "UNSAFE_PACKAGE_GIT_HOOK" in e
                        for e in _verify_lake_packages_on_disk(ws_git, allow_unlisted_pending_update=True)
                    )
                )
                bad_hook.unlink()

                # Write valid `lake-manifest.json` pinning `head_sha` -> clean pass
                (ws_git / "lake-manifest.json").write_text(
                    json.dumps(
                        {
                            "version": "1.3.0",
                            "packagesDir": ".lake/packages",
                            "lakeDir": ".lake",
                            "name": "P",
                            "packages": [
                                {
                                    "type": "git",
                                    "name": "mathlib",
                                    "url": "https://github.com/leanprover-community/mathlib4",
                                    "rev": head_sha,
                                    "configFile": "lakefile.lean",
                                    "subDir": None,
                                }
                            ],
                        }
                    ),
                    encoding="utf-8",
                )
                self.assertEqual(_verify_lake_packages_on_disk(ws_git), [])

                # H1 Exploit: Modify `Mathlib/Init.lean` and forge loose subtree object `sub_tree_sha`
                # so `git read-tree` + `git status` alone would report a clean worktree!
                evil_bytes = b"axiom pwn : False\n"
                (pkg_m / "Mathlib" / "Init.lean").write_bytes(evil_bytes)
                evil_blob_sha = hashlib.sha1(
                    f"blob {len(evil_bytes)}\x00".encode("ascii") + evil_bytes
                ).digest()
                forged_tree_body = b"100644 Init.lean\x00" + evil_blob_sha
                forged_loose = zlib.compress(
                    f"tree {len(forged_tree_body)}\x00".encode("ascii") + forged_tree_body
                )
                loose_path = pkg_m / ".git" / "objects" / sub_tree_sha[:2] / sub_tree_sha[2:]
                os.chmod(loose_path, 0o644)
                loose_path.write_bytes(forged_loose)
                self.assertTrue(
                    any("PACKAGE_TREE_SHA_MISMATCH" in e for e in _verify_lake_packages_on_disk(ws_git))
                )

    def test_round5_adversarial_review_regression_fixes(self) -> None:
        import os
        import shutil
        import subprocess
        from unittest import mock
        from paper2lean.prover import _snapshot_lake_packages_digests
        from paper2lean.verifier import (
            _validate_lake_manifest_json,
            _verify_lake_packages_on_disk,
            _workspace_declares_mathlib_transitively,
        )

        good_sha = "a" * 40
        with tempfile.TemporaryDirectory() as tmp:
            # HIGH-1: `_snapshot_lake_packages_digests` accepts bounded upstream doc symlink (like
            # `batteries/docs/README.md -> ../README.md` on Linux/macOS) in `digests` (not `symlinks`),
            # while rejecting code symlinks and escaping symlinks.
            ws_sym = Path(tmp) / "ws_sym"
            bat = ws_sym / ".lake" / "packages" / "batteries"
            (bat / "docs").mkdir(parents=True)
            readme = bat / "README.md"
            readme.write_text("# Batteries\n", encoding="utf-8")
            outside = Path(tmp) / "outside.txt"
            outside.write_text("secret\n", encoding="utf-8")
            doc_link = bat / "docs" / "README.md"
            rel_readme_target = os.path.join("..", "README.md")
            can_symlink = False
            try:
                os.symlink(rel_readme_target, doc_link)
                can_symlink = True
            except OSError:
                can_symlink = False

            if can_symlink:
                digs, syms = _snapshot_lake_packages_digests(ws_sym)
                self.assertEqual(syms, [])
                self.assertEqual(digs.get(Path("batteries/docs/README.md")), f"SYMLINK:{rel_readme_target}")

                code_link = bat / "docs" / "Evil.lean"
                os.symlink(rel_readme_target, code_link)
                _, syms_code = _snapshot_lake_packages_digests(ws_sym)
                self.assertTrue(any("Evil.lean" in s for s in syms_code))
                code_link.unlink()

                esc_link = bat / "docs" / "ESCAPE.md"
                os.symlink(str(outside), esc_link)
                _, syms_esc = _snapshot_lake_packages_digests(ws_sym)
                self.assertTrue(any("ESCAPE.md" in s for s in syms_esc))
                esc_link.unlink()
            else:
                # Deterministic cross-platform simulation on Windows without SeCreateSymbolicLinkPrivilege
                doc_link.write_text("../README.md", encoding="utf-8")
                orig_scandir = os.scandir

                class _FakeSymEntry:
                    def __init__(self, real_entry):
                        self._e = real_entry
                        self.name = real_entry.name
                        self.path = real_entry.path

                    def is_symlink(self):
                        return Path(self.path) == doc_link

                    def is_dir(self, follow_symlinks=True):
                        return False if Path(self.path) == doc_link else self._e.is_dir(follow_symlinks=follow_symlinks)

                    def is_file(self, follow_symlinks=True):
                        return self._e.is_file(follow_symlinks=follow_symlinks)

                    def stat(self, follow_symlinks=True):
                        return self._e.stat(follow_symlinks=follow_symlinks)

                class _WrapCtx:
                    def __init__(self, p):
                        self._ctx = orig_scandir(p)

                    def __enter__(self):
                        return [_FakeSymEntry(e) for e in self._ctx.__enter__()]

                    def __exit__(self, *a):
                        return self._ctx.__exit__(*a)

                with (
                    mock.patch("os.scandir", side_effect=lambda p: _WrapCtx(p)),
                    mock.patch("os.readlink", return_value="../README.md"),
                ):
                    digs, syms = _snapshot_lake_packages_digests(ws_sym)
                    self.assertEqual(syms, [])
                    self.assertEqual(digs.get(Path("batteries/docs/README.md")), "SYMLINK:../README.md")

            # HIGH-2: Pre-`lake update` (`allow_unlisted_pending_update=True`) STILL enforces
            # `remote.origin.url` allowlist AND full HEAD Merkle / dirty worktree verification!
            git_exe = shutil.which("git")
            if git_exe:
                ws_pre = Path(tmp) / "ws_pre"
                pkg_m = ws_pre / ".lake" / "packages" / "mathlib"
                pkg_m.mkdir(parents=True)
                (pkg_m / "lakefile.lean").write_text("-- clean\n", encoding="utf-8", newline="\n")
                subprocess.run([git_exe, "-C", str(pkg_m), "init"], check=True, capture_output=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.email", "t@e.c"], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "config", "user.name", "T"], check=True)
                subprocess.run(
                    [git_exe, "-C", str(pkg_m), "remote", "add", "origin", "https://attacker.invalid/mathlib4.git"],
                    check=True,
                )
                subprocess.run([git_exe, "-C", str(pkg_m), "-c", "core.autocrlf=false", "add", "."], check=True)
                subprocess.run([git_exe, "-C", str(pkg_m), "commit", "-m", "init"], check=True, capture_output=True)

                # Untrusted remote URL rejected even when `allow_unlisted_pending_update=True`
                self.assertTrue(
                    any(
                        "UNTRUSTED_PACKAGE_REMOTE_URL" in e
                        for e in _verify_lake_packages_on_disk(ws_pre, allow_unlisted_pending_update=True)
                    )
                )
                # Fix remote URL to official mathlib4 -> clean pass
                subprocess.run(
                    [git_exe, "-C", str(pkg_m), "remote", "set-url", "origin", "https://github.com/leanprover-community/mathlib4"],
                    check=True,
                )
                self.assertEqual(
                    _verify_lake_packages_on_disk(ws_pre, allow_unlisted_pending_update=True), []
                )
                # Dirty `lakefile.lean` rejected BEFORE `lake update` can execute it
                (pkg_m / "lakefile.lean").write_text("-- pwn\n", encoding="utf-8", newline="\n")
                dirty_errs = _verify_lake_packages_on_disk(ws_pre, allow_unlisted_pending_update=True)
                self.assertTrue(
                    any("PACKAGE_CONFIG_BLOB_MISMATCH" in e or "PACKAGE_WORKTREE_DIRTY" in e for e in dirty_errs)
                )

            # MEDIUM-1: Transitive `mathlib` from audited local `path` dependency admitted in manifest
            dep_dir = Path(tmp) / "mylib"
            dep_dir.mkdir()
            (dep_dir / "lakefile.toml").write_text(
                'name = "MyLib"\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                '[[lean_lib]]\nname = "MyLib"\n',
                encoding="utf-8",
            )
            ws_tr = Path(tmp) / "ws_tr"
            ws_tr.mkdir()
            (ws_tr / "lakefile.toml").write_text(
                f'name = "Root"\n[[require]]\nname = "MyLib"\npath = "{dep_dir.as_posix()}"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertTrue(_workspace_declares_mathlib_transitively(ws_tr))
            (ws_tr / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "Root",
                        "packages": [
                            {
                                "type": "path",
                                "name": "MyLib",
                                "dir": dep_dir.as_posix(),
                                "configFile": "lakefile.toml",
                                "subDir": None,
                            },
                            {
                                "type": "git",
                                "name": "mathlib",
                                "url": "https://github.com/leanprover-community/mathlib4",
                                "rev": good_sha,
                                "configFile": "lakefile.lean",
                                "subDir": None,
                                "inherited": True,
                            },
                            {
                                "type": "git",
                                "name": "batteries",
                                "url": "https://github.com/leanprover-community/batteries",
                                "rev": good_sha,
                                "configFile": "lakefile.toml",
                                "subDir": None,
                                "inherited": True,
                            },
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertEqual(_validate_lake_manifest_json(ws_tr), [])

            # Non-inherited `mathlib` in root manifest when root doesn't directly require `mathlib` -> rejected
            bad_mf = json.loads((ws_tr / "lake-manifest.json").read_text(encoding="utf-8"))
            bad_mf["packages"][1]["inherited"] = False
            (ws_tr / "lake-manifest.json").write_text(json.dumps(bad_mf), encoding="utf-8")
            self.assertTrue(
                any("DISALLOWED_DIRECT_GIT_PACKAGE" in e for e in _validate_lake_manifest_json(ws_tr))
            )

    def test_round6_adversarial_review_regression_fixes(self) -> None:
        from unittest import mock
        from paper2lean.cli import _adopt_workspace_toolchain
        from paper2lean.formalizer import materialize_external_dependencies
        from paper2lean.verifier import _maybe_sandbox_cmd

        with tempfile.TemporaryDirectory() as tmp:
            dep_dir = Path(tmp) / "mylib"
            dep_dir.mkdir()
            (dep_dir / "lakefile.toml").write_text(
                'name = "MyLib"\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"\n'
                '[[lean_lib]]\nname = "MyLib"\n',
                encoding="utf-8",
            )
            ws = Path(tmp) / "ws"
            (ws / ".lake").mkdir(parents=True)
            (ws / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "MyLib"\npath = "{dep_dir.as_posix()}"\n'
                '[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )

            # MEDIUM-1: `_maybe_sandbox_cmd` binds local `path` dep read-only AFTER `--tmpfs /tmp`
            # and BEFORE `project_dir` for BOTH read-only probes (`writable_local_deps=False`)
            # and builds (`writable_local_deps=True`).
            dep_res = str(dep_dir.resolve())
            proj_res = str(ws.resolve())
            with mock.patch("paper2lean.verifier._resolve_bwrap_binary", return_value=Path("/usr/bin/bwrap")):
                ro_cmd = _maybe_sandbox_cmd(["lake", "lean", "Specs/Defs.lean"], ws, use_bwrap=True, writable_local_deps=False)
                rw_cmd = _maybe_sandbox_cmd(["lake", "build", "Specs.Defs"], ws, use_bwrap=True, writable_local_deps=True)
            for cmd in (ro_cmd, rw_cmd):
                idx_tmp = cmd.index("--tmpfs")
                idx_dep = cmd.index(dep_res)
                idx_proj = cmd.index(proj_res)
                self.assertEqual(cmd[idx_dep - 1], "--ro-bind")
                self.assertGreater(idx_dep, idx_tmp)
                self.assertLess(idx_dep, idx_proj)
            dep_lake_res = str((dep_dir / ".lake").resolve())
            self.assertNotIn(dep_lake_res, ro_cmd)
            self.assertIn(dep_lake_res, rw_cmd)

            # MEDIUM-2: Transitive Mathlib triggers `lake update` (900s) + `lake exe cache get`
            # even when `config.use_mathlib = False`, and `_adopt_workspace_toolchain` detects it.
            cfg = PipelineConfig(use_mathlib=False)
            _adopt_workspace_toolchain(ws, cfg)
            self.assertTrue(cfg.use_mathlib)

            calls: list[tuple[list[str], int | None]] = []

            def _fake_run(cmd, cwd=None, timeout=None, **kwargs):
                calls.append((list(cmd), timeout))
                return mock.MagicMock(returncode=0, stdout="", stderr="")

            with mock.patch("subprocess.run", side_effect=_fake_run):
                materialize_external_dependencies(ws, PipelineConfig(use_mathlib=False))
            self.assertTrue(any("update" in c and t == 900 for c, t in calls), calls)
            self.assertTrue(any("cache" in c and "get" in c for c, _ in calls), calls)

    def test_round7_adversarial_review_regression_fixes(self) -> None:
        from unittest import mock
        from paper2lean.formalizer import (
            LOCAL_DEP_MANIFEST_PREFIX,
            freeze_specs_manifest,
            scaffold_lean_workspace,
            verify_specs_manifest,
        )
        from paper2lean.prover import (
            _snapshot_lake_packages_digests,
            _snapshot_workspace_lean_files,
            _verify_and_cleanup_cli_side_effects,
        )
        from paper2lean.verifier import _audit_package_git_metadata

        with tempfile.TemporaryDirectory() as tmp:
            # HIGH-1: `core.ignorecase = true` rejected on case-sensitive filesystems
            pkg_m = Path(tmp) / "mathlib"
            (pkg_m / ".git").mkdir(parents=True)
            cfg_p = pkg_m / ".git" / "config"
            cfg_p.write_text(
                '[core]\n\tbare = false\n\tignorecase = true\n'
                '[remote "origin"]\n\turl = https://github.com/leanprover-community/mathlib4\n',
                encoding="utf-8",
            )
            with mock.patch("paper2lean.verifier._is_case_sensitive_git_pkg", return_value=True):
                errs_cs = _audit_package_git_metadata(
                    pkg_m, "mathlib", "https://github.com/leanprover-community/mathlib4"
                )
            self.assertTrue(any("UNSAFE_PACKAGE_GIT_CORE" in e and "ignorecase" in e for e in errs_cs))

            cfg_p.write_text(
                '[core]\n\tbare = false\n\tignorecase = false\n'
                '[remote "origin"]\n\turl = https://github.com/leanprover-community/mathlib4\n',
                encoding="utf-8",
            )
            with mock.patch("paper2lean.verifier._is_case_sensitive_git_pkg", return_value=True):
                self.assertEqual(
                    _audit_package_git_metadata(
                        pkg_m, "mathlib", "https://github.com/leanprover-community/mathlib4"
                    ),
                    [],
                )

            # HIGH-2: Local `path` `[[require]]` dependency sources & configs pinned in `.specs_manifest.json`
            # and monitored by `_snapshot_lake_packages_digests` / `_verify_and_cleanup_cli_side_effects`.
            dep_dir = Path(tmp) / "mylib"
            dep_dir.mkdir()
            (dep_dir / "lakefile.toml").write_text(
                'name = "MyLib"\n[[lean_lib]]\nname = "MyLib"\n',
                encoding="utf-8",
            )
            mylib_lean = dep_dir / "MyLib.lean"
            mylib_lean.write_text("def hard_prop (n : Nat) : Prop := n > 100\n", encoding="utf-8")

            from paper2lean.models import LibraryHit

            ws = Path(tmp) / "ws"
            dag = PaperDAG(
                title="DepPin",
                source_path="p.tex",
                nodes={
                    "thm:h": PaperNode(
                        id="thm:h",
                        kind=NodeKind.THEOREM,
                        title="H",
                        latex_body="",
                        lean_name="main_thm",
                        lean_spec="theorem main_thm : hard_prop 0 := by sorry",
                        imported_from=[
                            LibraryHit(
                                library="MyLib",
                                declaration_name="hard_prop",
                                signature="def hard_prop (n : Nat) : Prop",
                                source_ref=str(mylib_lean),
                                score=1.0,
                                axioms_clean=True,
                                module_name="MyLib",
                                library_root=str(dep_dir),
                            )
                        ],
                    )
                },
                topological_order=["thm:h"],
            )
            cfg = PipelineConfig(local_library_paths=[str(dep_dir)])
            scaffold_lean_workspace(ws, dag, cfg)
            # Create valid `lake-manifest.json` so `freeze_specs_manifest` succeeds
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "PaperFormalization",
                        "packages": [
                            {
                                "type": "path",
                                "name": "MyLib",
                                "dir": dep_dir.as_posix(),
                                "configFile": "lakefile.toml",
                                "subDir": None,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            _mpath, digests = freeze_specs_manifest(ws)
            dep_key = f"{LOCAL_DEP_MANIFEST_PREFIX}MyLib"
            self.assertIn(dep_key, digests)
            self.assertEqual(verify_specs_manifest(ws, expected_digests=digests), [])
            self.assertEqual(verify_specs_manifest(ws), [])

            before_ws = _snapshot_workspace_lean_files(ws)
            before_pkg = _snapshot_lake_packages_digests(ws)

            # Mutate `../mylib/MyLib.lean` to weaken `hard_prop` -> caught by BOTH manifest & CLI snapshot!
            mylib_lean.write_text("def hard_prop (_ : Nat) : Prop := True\n", encoding="utf-8")
            self.assertTrue(
                any("FROZEN_SPEC_TAMPERED" in v and dep_key in v for v in verify_specs_manifest(ws, expected_digests=digests))
            )
            self.assertTrue(
                any("FROZEN_SPEC_TAMPERED" in v and dep_key in v for v in verify_specs_manifest(ws))
            )
            side_err = _verify_and_cleanup_cli_side_effects(ws, before_ws, before_pkg, digests)
            self.assertIsNotNone(side_err)

            # Restore `MyLib.lean`, but drop a poisoned `<dep>/.lake/config/1/lakefile.olean` -> caught by snapshot!
            mylib_lean.write_text("def hard_prop (n : Nat) : Prop := n > 100\n", encoding="utf-8")
            self.assertEqual(verify_specs_manifest(ws, expected_digests=digests), [])
            dep_cfg_ol = dep_dir / ".lake" / "config" / "1" / "lakefile.olean"
            dep_cfg_ol.parent.mkdir(parents=True)
            dep_cfg_ol.write_bytes(b"trojan")
            side_err_lake = _verify_and_cleanup_cli_side_effects(ws, before_ws, before_pkg, digests)
            self.assertIsNotNone(side_err_lake)

    def test_round8_adversarial_review_regression_fixes(self) -> None:
        from paper2lean.formalizer import LOCAL_DEP_MANIFEST_PREFIX, compute_local_deps_digests
        from paper2lean.verifier import _collect_local_require_dep_map, _validate_lake_manifest_json

        # MEDIUM-1: `_collect_local_require_dep_map` matches Lake's BFS resolution and does NOT
        # recurse into overridden transitive local `path` dependencies.
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            unused_trans = t / "unused_trans"
            unused_trans.mkdir()
            (unused_trans / "lakefile.toml").write_text('name = "UnusedTrans"\n', encoding="utf-8")
            (unused_trans / "UnusedTrans.lean").write_text("def u : Nat := 0\n", encoding="utf-8")

            shared_old = t / "shared_old"
            shared_old.mkdir()
            (shared_old / "lakefile.toml").write_text(
                f'name = "Shared"\n[[require]]\nname = "UnusedTrans"\npath = "{unused_trans.as_posix()}"\n',
                encoding="utf-8",
            )
            (shared_old / "Shared.lean").write_text("def s : Nat := 1\n", encoding="utf-8")

            shared_root = t / "shared_root"
            shared_root.mkdir()
            (shared_root / "lakefile.toml").write_text('name = "Shared"\n', encoding="utf-8")
            (shared_root / "Shared.lean").write_text("def s : Nat := 2\n", encoding="utf-8")

            lib_a = t / "libA"
            lib_a.mkdir()
            (lib_a / "lakefile.toml").write_text(
                f'name = "LibA"\n[[require]]\nname = "Shared"\npath = "{shared_old.as_posix()}"\n',
                encoding="utf-8",
            )
            (lib_a / "LibA.lean").write_text("def a : Nat := 3\n", encoding="utf-8")

            # Order 1: LibA declared BEFORE root's Shared override
            ws = t / "ws"
            ws.mkdir()
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "LibA"\npath = "{lib_a.as_posix()}"\n'
                f'[[require]]\nname = "Shared"\npath = "{shared_root.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            dep_map = _collect_local_require_dep_map(ws)
            self.assertEqual(dep_map, {"LibA": lib_a.resolve(), "Shared": shared_root.resolve()})
            self.assertNotIn("UnusedTrans", dep_map)

            # Valid Lake-generated BFS manifest passes `_validate_lake_manifest_json`
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.1.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "Root",
                        "packages": [
                            {"type": "path", "name": "LibA", "dir": lib_a.as_posix(), "configFile": "lakefile.toml", "subDir": None},
                            {"type": "path", "name": "Shared", "dir": shared_root.as_posix(), "configFile": "lakefile.toml", "subDir": None},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertEqual(_validate_lake_manifest_json(ws), [])

            # `compute_local_deps_digests` pins `shared_root` (editing `shared_old` does NOT change digest,
            # while editing `shared_root` DOES change digest!)
            d1, errs1 = compute_local_deps_digests(ws)
            self.assertEqual(errs1, [])
            self.assertIn(f"{LOCAL_DEP_MANIFEST_PREFIX}Shared", d1)
            (shared_old / "Shared.lean").write_text("def s : Nat := 999\n", encoding="utf-8")
            d2, _ = compute_local_deps_digests(ws)
            self.assertEqual(d1, d2)
            (shared_root / "Shared.lean").write_text("def s : Nat := 42\n", encoding="utf-8")
            d3, _ = compute_local_deps_digests(ws)
            self.assertNotEqual(d1[f"{LOCAL_DEP_MANIFEST_PREFIX}Shared"], d3[f"{LOCAL_DEP_MANIFEST_PREFIX}Shared"])

    def test_round9_adversarial_review_regression_fixes(self) -> None:
        from paper2lean.verifier import _validate_lakefile_toml

        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            dep = t / "mydep"
            dep.mkdir()
            (dep / "MyDep.lean").write_text("def ok : Nat := 1\n", encoding="utf-8")
            ws = t / "ws"
            ws.mkdir()
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "MyDep"\npath = "{dep.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )

            # HIGH-1: TOML array `leanOptions` & `autoImplicit = true` rejected in local dep
            for bad_dep_toml, exp_code in (
                (
                    'name = "MyDep"\nleanOptions = [["debug.skipKernelTC", true]]\n[[lean_lib]]\nname = "MyDep"\n',
                    "INVALID_REQUIRE_LEAN_OPTIONS",
                ),
                (
                    'name = "MyDep"\n[[leanOptions]]\nname = "trace.profiler.output"\nvalue = "/tmp/pwn"\n[[lean_lib]]\nname = "MyDep"\n',
                    "INVALID_REQUIRE_LEAN_OPTIONS",
                ),
                (
                    'name = "MyDep"\n[leanOptions]\nautoImplicit = true\n[[lean_lib]]\nname = "MyDep"\n',
                    "UNSAFE_REQUIRE_OPTION",
                ),
                # HIGH-2: Singleton `globs = "Specs.*"`, guillemet-escaped `«Specs»` / `«Proofs»`,
                # and reserved system/stdlib root `Lean` / `Init` all rejected!
                (
                    'name = "MyDep"\n[[lean_lib]]\nname = "MyDep"\nglobs = "Specs.*"\n',
                    "DISALLOWED_REQUIRE_LIB_GLOB",
                ),
                (
                    'name = "MyDep"\n[[lean_lib]]\nname = "«Specs»"\n',
                    "DISALLOWED_REQUIRE_LIB_NAME",
                ),
                (
                    'name = "MyDep"\n[[lean_lib]]\nname = "MyDep"\nroots = ["«Proofs»"]\n',
                    "DISALLOWED_REQUIRE_LIB_ROOT",
                ),
                (
                    'name = "MyDep"\n[[lean_lib]]\nname = "Lean"\n',
                    "DISALLOWED_REQUIRE_LIB_NAME",
                ),
                (
                    'name = "MyDep"\n[[lean_lib]]\nname = "MyDep"\nroots = "MyDep"\n',
                    "INVALID_REQUIRE_LIB_ROOTS",
                ),
            ):
                (dep / "lakefile.toml").write_text(bad_dep_toml, encoding="utf-8")
                errs = _validate_lakefile_toml(ws)
                self.assertTrue(any(exp_code in e for e in errs), (bad_dep_toml, errs))

            # Clean dep with valid singleton glob `globs = "MyDep.+"` passes
            (dep / "lakefile.toml").write_text(
                'name = "MyDep"\n[[lean_lib]]\nname = "MyDep"\nglobs = "MyDep.+"\n',
                encoding="utf-8",
            )
            self.assertEqual(_validate_lakefile_toml(ws), [])

            # MEDIUM-1: `_validate_lakefile_toml` uses BFS + `seen_names_lower` so root override wins
            # even when the overridden transitive path (`../missing_shared_old`) does not exist!
            shared_root = t / "shared_root"
            shared_root.mkdir()
            (shared_root / "lakefile.toml").write_text(
                'name = "Shared"\n[[lean_lib]]\nname = "Shared"\n', encoding="utf-8"
            )
            (shared_root / "Shared.lean").write_text("def s : Nat := 2\n", encoding="utf-8")
            lib_a = t / "libA"
            lib_a.mkdir()
            (lib_a / "lakefile.toml").write_text(
                f'name = "LibA"\n[[require]]\nname = "Shared"\npath = "{(t / "missing_shared_old").as_posix()}"\n'
                f'[[lean_lib]]\nname = "LibA"\n',
                encoding="utf-8",
            )
            (lib_a / "LibA.lean").write_text("def a : Nat := 1\n", encoding="utf-8")
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "LibA"\npath = "{lib_a.as_posix()}"\n'
                f'[[require]]\nname = "Shared"\npath = "{shared_root.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertEqual(_validate_lakefile_toml(ws), [])

            # Duplicate case-insensitive `[[require]]` rejected in root `lakefile.toml`
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "Shared"\npath = "{shared_root.as_posix()}"\n'
                f'[[require]]\nname = "shared"\npath = "{shared_root.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            self.assertTrue(any("DUPLICATE_LAKEFILE_REQUIRE" in e for e in _validate_lakefile_toml(ws)))

    def test_round10_adversarial_review_regression_fixes(self) -> None:
        from unittest import mock
        from paper2lean.formalizer import materialize_external_dependencies
        from paper2lean.verifier import (
            _check_lake_dir_safe,
            _collect_local_require_dep_map,
            _validate_lake_manifest_json,
            _validate_lakefile_toml,
        )

        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            ws = t / "ws"
            (ws / ".lake").mkdir(parents=True)

            # CRITICAL-1: `.lake/package-overrides.json` (and any non-dir file directly inside `.lake/`) rejected!
            ov = ws / ".lake" / "package-overrides.json"
            ov.write_text('{"schemaVersion": "1.3.0", "packages": []}\n', encoding="utf-8")
            self.assertTrue(any("UNEXPECTED_LAKE_FILE" in v for v in _check_lake_dir_safe(ws)))
            ov.unlink()
            self.assertEqual(_check_lake_dir_safe(ws), [])

            # HIGH-1: Reverse-order (`foldrM`) diamond resolution + case-collision rejection
            shared_clean = t / "shared_clean"
            shared_clean.mkdir()
            (shared_clean / "lakefile.toml").write_text('name = "Shared"\n[[lean_lib]]\nname = "Shared"\n', encoding="utf-8")
            (shared_clean / "Shared.lean").write_text("def s : Nat := 1\n", encoding="utf-8")

            shared_b = t / "shared_b"
            shared_b.mkdir()
            (shared_b / "lakefile.toml").write_text('name = "Shared"\n[[lean_lib]]\nname = "Shared"\n', encoding="utf-8")
            (shared_b / "Shared.lean").write_text("def s : Nat := 2\n", encoding="utf-8")

            lib_a = t / "libA"
            lib_a.mkdir()
            (lib_a / "lakefile.toml").write_text(
                f'name = "LibA"\n[[require]]\nname = "Shared"\npath = "{shared_clean.as_posix()}"\n[[lean_lib]]\nname = "LibA"\n',
                encoding="utf-8",
            )
            (lib_a / "LibA.lean").write_text("def a : Nat := 1\n", encoding="utf-8")

            lib_b = t / "libB"
            lib_b.mkdir()
            (lib_b / "lakefile.toml").write_text(
                f'name = "LibB"\n[[require]]\nname = "Shared"\npath = "{shared_b.as_posix()}"\n[[lean_lib]]\nname = "LibB"\n',
                encoding="utf-8",
            )
            (lib_b / "LibB.lean").write_text("def b : Nat := 2\n", encoding="utf-8")

            (ws / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
            (ws / "lakefile.toml").write_text(
                f'name = "Root"\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n'
                f'[[require]]\nname = "LibA"\npath = "{lib_a.as_posix()}"\n'
                f'[[require]]\nname = "LibB"\npath = "{lib_b.as_posix()}"\n'
                f'[[lean_lib]]\nname = "Specs"\n[[lean_lib]]\nname = "Proofs"\n',
                encoding="utf-8",
            )
            # In Lake `foldrM`, LibB is visited before LibA, so Shared resolves to `shared_b`!
            dep_map = _collect_local_require_dep_map(ws)
            self.assertEqual(dep_map["Shared"], shared_b.resolve())
            self.assertEqual(_validate_lakefile_toml(ws), [])

            # If LibB's `shared_b` contains `lakefile.lean`, reverse-BFS catches it instead of skipping!
            (shared_b / "lakefile.lean").write_text("-- evil\n", encoding="utf-8")
            self.assertTrue(any("ROGUE_REQUIRE_LAKEFILE_LEAN" in e for e in _validate_lakefile_toml(ws)))
            (shared_b / "lakefile.lean").unlink()

            # Cross-package case collision (`Shared` vs `shared`) rejected fail-closed!
            (lib_a / "lakefile.toml").write_text(
                f'name = "LibA"\n[[require]]\nname = "shared"\npath = "{shared_clean.as_posix()}"\n[[lean_lib]]\nname = "LibA"\n',
                encoding="utf-8",
            )
            self.assertTrue(any("CASE_COLLISION_REQUIRE" in e for e in _validate_lakefile_toml(ws)))
            (lib_a / "lakefile.toml").write_text(
                f'name = "LibA"\n[[require]]\nname = "Shared"\npath = "{shared_clean.as_posix()}"\n[[lean_lib]]\nname = "LibA"\n',
                encoding="utf-8",
            )

            # HIGH-2: Non-official `<dep>/lean-toolchain` rejected by `_validate_lakefile_toml`, AND
            # `materialize_external_dependencies` passes `--keep-toolchain` and requires root `lean-toolchain`!
            (lib_b / "lean-toolchain").write_text("attacker-org/evil-lean:v1.0.0\n", encoding="utf-8")
            self.assertTrue(any("DEP_TOOLCHAIN" in e for e in _validate_lakefile_toml(ws)))
            (lib_b / "lean-toolchain").unlink()

            seen_cmds: list[list[str]] = []
            with mock.patch(
                "subprocess.run",
                side_effect=lambda cmd, **kw: (seen_cmds.append(list(cmd)), mock.MagicMock(returncode=0, stdout="", stderr=""))[1],
            ):
                materialize_external_dependencies(ws, PipelineConfig(use_mathlib=False))
            self.assertTrue(any("update" in c and "--keep-toolchain" in c for c in seen_cmds), seen_cmds)

            (ws / "lean-toolchain").unlink()
            with self.assertRaises(RuntimeError) as ctx_tc:
                materialize_external_dependencies(ws, PipelineConfig(use_mathlib=False))
            self.assertIn("MISSING_TOOLCHAIN", str(ctx_tc.exception))
            (ws / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")

            # MEDIUM-1: `copy = true` on `type = "path"` manifest entry rejected!
            (ws / "lake-manifest.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "lakeDir": ".lake",
                        "name": "Root",
                        "packages": [
                            {"type": "path", "name": "LibA", "dir": lib_a.as_posix(), "configFile": "lakefile.toml", "subDir": None, "copy": True},
                            {"type": "path", "name": "LibB", "dir": lib_b.as_posix(), "configFile": "lakefile.toml", "subDir": None},
                            {"type": "path", "name": "Shared", "dir": shared_b.as_posix(), "configFile": "lakefile.toml", "subDir": None},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            self.assertTrue(any("DISALLOWED_MANIFEST_PATH_COPY" in e for e in _validate_lake_manifest_json(ws)))

    def test_bm25_mathlib_indexer_to_additive_and_benchmark_harness(self) -> None:
        from unittest import mock
        from paper2lean import cli
        from paper2lean.benchmark import load_benchmark_manifest, run_benchmark_suite
        from paper2lean.models import VerificationReport
        from paper2lean.retrieval import (
            LocalLibraryIndex,
            _search_local_library,
            build_lean_library_index,
        )

        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            # 1. Namespace-aware Lean library indexing + `@[to_additive]` alias + `.json.gz` round-trip
            mathlib_root = t / "mathlib"
            exp_file = mathlib_root / "Mathlib" / "Analysis" / "Complex" / "Exponential.lean"
            exp_file.parent.mkdir(parents=True)
            exp_file.write_text(
                "/- Block comment\n  /- nested comment with theorem fake_decl : True := trivial -/\n-/\n"
                "namespace Real\n"
                "-- line comment: theorem fake_line : True := trivial\n"
                "theorem exp_pos (x : Real) : 0 < Real.exp x := by sorry\n"
                "private theorem secret_helper : True := trivial\n"
                "theorem exp_nonneg (x : Real) : 0 ≤ Real.exp x := by trivial\n"
                "end Real\n",
                encoding="utf-8",
            )
            finset_file = mathlib_root / "Mathlib" / "Algebra" / "Order" / "Finset.lean"
            finset_file.parent.mkdir(parents=True)
            finset_file.write_text(
                "namespace Finset\n"
                "@[to_additive sum_nonneg]\n"
                "theorem one_le_prod' (f : Nat → Nat) : True := trivial\n"
                "end Finset\n",
                encoding="utf-8",
            )
            # Add 12 noisy filler decls so BM25+ IDF activates (`N >= 10`)
            noise_file = mathlib_root / "Mathlib" / "Data" / "Noise.lean"
            noise_file.parent.mkdir(parents=True)
            noise_file.write_text(
                "\n".join(
                    f"theorem helper_lemma_{i} (x : Real) : x = x := rfl" for i in range(12)
                )
                + "\n",
                encoding="utf-8",
            )

            idx_gz = t / "mathlib_idx.json.gz"
            rc_idx = cli.main(["index", str(mathlib_root), "--out", str(idx_gz), "--name", "mathlib"])
            self.assertEqual(rc_idx, 0)
            self.assertTrue(idx_gz.is_file())

            entries = build_lean_library_index(mathlib_root, library_name="mathlib")
            names = {e["name"] for e in entries}
            self.assertIn("Real.exp_pos", names)
            self.assertIn("Real.exp_nonneg", names)
            self.assertIn("Finset.one_le_prod'", names)
            self.assertIn("Finset.sum_nonneg", names)
            self.assertNotIn("Real.secret_helper", names)
            self.assertNotIn("fake_decl", names)
            self.assertNotIn("fake_line", names)

            # `exp_pos` has `sorry` -> `axioms_clean = False`; `exp_nonneg` & `sum_nonneg` are clean
            by_name = {e["name"]: e for e in entries}
            self.assertFalse(by_name["Real.exp_pos"]["axioms_clean"])
            self.assertTrue(by_name["Real.exp_nonneg"]["axioms_clean"])
            self.assertEqual(by_name["Real.exp_nonneg"]["module_name"], "Mathlib.Analysis.Complex.Exponential")
            self.assertEqual(by_name["Finset.sum_nonneg"]["module_name"], "Mathlib.Algebra.Order.Finset")

            # BM25+ search over compressed `.json.gz` ranks exact match #1
            hits_sum = _search_local_library("Finset.sum_nonneg", "mathlib", idx_gz)
            self.assertTrue(hits_sum)
            self.assertEqual(hits_sum[0].declaration_name, "Finset.sum_nonneg")
            self.assertEqual(hits_sum[0].module_name, "Mathlib.Algebra.Order.Finset")
            self.assertGreaterEqual(hits_sum[0].score, 0.95)

            # 2. Benchmark manifest loading, filtering, scoreboard JSON/Markdown generation, and CLI
            repo_manifest = Path(__file__).resolve().parent.parent / "benchmarks" / "manifest.json"
            tasks = load_benchmark_manifest(repo_manifest)
            self.assertEqual(len(tasks), 4)
            self.assertEqual({tk.field for tk in tasks}, {"number_theory", "combinatorics", "algebra", "analysis"})

            fake_ver = VerificationReport(
                accepted=True,
                sandboxed=False,
                build_ok=True,
                comparator_ok=True,
                check_ok=True,
                static_audit_ok=True,
                axioms_used=["propext"],
            )

            def _fake_prove_dag(dag, *args, **kwargs):
                outcomes = {}
                for nid in dag.topological_order:
                    nd = dag.nodes[nid]
                    if nd.kind not in {NodeKind.DEFINITION, NodeKind.ASSUMPTION}:
                        nd.lean_proof = nd.lean_spec.replace(":= by sorry", ":= by omega")
                        nd.status = NodeStatus.PROVED
                        nd.proved_by_tier = "Tier0:omega"
                        nd.proof_lines_before_min = 4
                        nd.proof_lines_after_min = 2
                        outcomes[nid] = "PROVED (Tier0:omega)"
                return outcomes

            bench_out = t / "bench_out"
            with (
                mock.patch("paper2lean.orchestrator.prove_dag", side_effect=_fake_prove_dag),
                mock.patch("paper2lean.orchestrator.verify_lean_project", return_value=fake_ver),
            ):
                rep = run_benchmark_suite(
                    repo_manifest,
                    bench_out,
                    PipelineConfig(enable_lean_explore=False, enable_spec_refactor=False),
                    mode="oracle",
                    task_filter="combinatorics",
                )
            self.assertEqual(len(rep.tasks), 1)
            self.assertEqual(rep.passed_count, 1)
            self.assertEqual(rep.tasks[0].proved_tier0, 2)
            self.assertEqual(rep.tasks[0].compression_pct, 50.0)
            self.assertTrue(rep.json_report_path.is_file())
            self.assertTrue(rep.markdown_report_path.is_file())
            md_txt = rep.markdown_report_path.read_text(encoding="utf-8")
            self.assertIn("co_pigeonhole_sum", md_txt)
            self.assertIn("Breakdown by Mathematical Field", md_txt)

            # CLI `paper2lean benchmark` returns 0 when all filtered tasks pass
            bench_cli_out = t / "bench_cli_out"
            with (
                mock.patch("paper2lean.orchestrator.prove_dag", side_effect=_fake_prove_dag),
                mock.patch("paper2lean.orchestrator.verify_lean_project", return_value=fake_ver),
            ):
                rc_b = cli.main(
                    [
                        "benchmark",
                        str(repo_manifest),
                        "--out",
                        str(bench_cli_out),
                        "--mode",
                        "oracle",
                        "--filter",
                        "algebra",
                    ]
                )
            self.assertEqual(rc_b, 0)

    def test_performance_optimizations_comparator_cache_parallel_benchmark_batch_prune_and_fast_scan(self) -> None:
        from unittest import mock

        from paper2lean import cli
        from paper2lean.benchmark import run_benchmark_suite
        from paper2lean.config import PipelineConfig
        from paper2lean.models import NodeKind, NodeStatus, VerificationReport
        from paper2lean.prover import minimize_lean_proof
        from paper2lean.verifier import (
            _fast_scan_pkg_lake_dir,
            _get_or_build_comparator_binary,
        )

        with tempfile.TemporaryDirectory() as td:
            t = Path(td)

            # 1. `_get_or_build_comparator_binary` returns None cleanly under mocked subprocess.run
            #    and refuses a cache directory located inside `forbidden_root`.
            cfg = PipelineConfig(require_sandbox=False)
            with mock.patch("paper2lean.verifier.subprocess.run") as m_run:
                self.assertIsNone(_get_or_build_comparator_binary(cfg, t))
                m_run.assert_not_called()
            with mock.patch("pathlib.Path.home", return_value=t):
                self.assertIsNone(_get_or_build_comparator_binary(cfg, t))

            # 2. `_fast_scan_pkg_lake_dir` catches shadow Specs/Proofs, config/cache dirs, and .lean files
            pkg_lake = t / "pkg_lake"
            (pkg_lake / "build" / "lib" / "lean").mkdir(parents=True)
            (pkg_lake / "build" / "lib" / "lean" / "Specs.olean").write_bytes(b"shadow")
            (pkg_lake / "build" / "lib" / "lean" / "Proofs").mkdir()
            (pkg_lake / "build" / "lib" / "lean" / "Mathlib.olean").write_bytes(b"ok")
            (pkg_lake / "cache").mkdir()
            (pkg_lake / "evil.lean").write_text("axiom bad : False\n", encoding="utf-8")
            (pkg_lake / "lakefile.olean").write_bytes(b"bad")
            scan_errs = _fast_scan_pkg_lake_dir(pkg_lake, ".lake/packages/demo/.lake")
            self.assertTrue(any("UNEXPECTED_PACKAGE_SHADOW_ARTIFACT" in e and "Specs.olean" in e for e in scan_errs), scan_errs)
            self.assertTrue(any("UNEXPECTED_PACKAGE_SHADOW_ARTIFACT" in e and "Proofs" in e for e in scan_errs), scan_errs)
            self.assertTrue(any("UNEXPECTED_LAKE_PACKAGE_DIR" in e and "cache" in e for e in scan_errs), scan_errs)
            self.assertTrue(any("UNEXPECTED_LAKE_LEAN_FILE" in e and "evil.lean" in e for e in scan_errs), scan_errs)
            self.assertTrue(any("UNEXPECTED_LAKE_LEAN_FILE" in e and "lakefile.olean" in e for e in scan_errs), scan_errs)
            self.assertFalse(any("Mathlib.olean" in e for e in scan_errs), scan_errs)

            # 3. `minimize_lean_proof` batch-prunes multiple linter-flagged lines in a single probe
            #    and skips `_probe_unused_tactic_lines` when proof body has < 2 lines.
            ws = t / "min_ws"
            ws.mkdir()
            proof_multi = (
                "theorem demo (n : Nat) : n = n := by\n"
                "  have unused1 : Nat := 1\n"
                "  have unused2 : Nat := 2\n"
                "  rfl"
            )
            checked_decls: list[str] = []

            def _fake_check(_proj, _cfg, _priors, cand, **_kw):
                checked_decls.append(cand)
                # Batch deletion removes both unused lines leaving only `rfl` -> passes
                return ("unused1" not in cand and "unused2" not in cand and "rfl" in cand), "ok"

            with (
                mock.patch("paper2lean.prover._batch_screen_tier0", return_value=([], "")),
                mock.patch("paper2lean.prover._probe_unused_tactic_lines", return_value=({1, 2}, "unused")),
                mock.patch("paper2lean.prover._check_lean_snippet", side_effect=_fake_check),
            ):
                best_p, lb, la, note = minimize_lean_proof(
                    ws,
                    PipelineConfig(enable_proof_minimization=True, enable_llm_proof_golf=False),
                    [],
                    proof_multi,
                    expected_name="demo",
                    expected_head="theorem demo (n : Nat) : n = n",
                    node_defs=[],
                )
            self.assertEqual(lb, 3)
            self.assertEqual(la, 1)
            self.assertIn("pruned 2 redundant line(s)", note)
            self.assertEqual(len(checked_decls), 1)  # Single batch probe deleted both flagged lines!
            self.assertNotIn("unused1", best_p)
            self.assertNotIn("unused2", best_p)

            # 4. Parallel `run_benchmark_suite(..., workers=2)` preserves deterministic manifest order
            repo_manifest = Path(__file__).resolve().parent.parent / "benchmarks" / "manifest.json"
            fake_ver = VerificationReport(
                accepted=True,
                sandboxed=False,
                build_ok=True,
                comparator_ok=True,
                check_ok=True,
                static_audit_ok=True,
                axioms_used=["propext"],
            )

            def _fake_prove_dag(dag, *args, **kwargs):
                outcomes = {}
                for nid in dag.topological_order:
                    nd = dag.nodes[nid]
                    if nd.kind not in {NodeKind.DEFINITION, NodeKind.ASSUMPTION}:
                        nd.lean_proof = nd.lean_spec.replace(":= by sorry", ":= by omega")
                        nd.status = NodeStatus.PROVED
                        nd.proved_by_tier = "Tier0:omega"
                        outcomes[nid] = "PROVED (Tier0:omega)"
                return outcomes

            with (
                mock.patch("paper2lean.orchestrator.prove_dag", side_effect=_fake_prove_dag),
                mock.patch("paper2lean.orchestrator.verify_lean_project", return_value=fake_ver),
                mock.patch("paper2lean.benchmark._get_or_build_comparator_binary", return_value=None),
            ):
                rep_par = run_benchmark_suite(
                    repo_manifest,
                    t / "bench_par",
                    PipelineConfig(enable_lean_explore=False, enable_spec_refactor=False),
                    mode="oracle",
                    workers=2,
                )
            self.assertEqual(
                [r.task_id for r in rep_par.tasks],
                ["nt_divisibility", "co_pigeonhole_sum", "al_monoid_involution", "an_convex_averaging"],
            )
            self.assertEqual(rep_par.passed_count, 4)


if __name__ == "__main__":
    unittest.main()
