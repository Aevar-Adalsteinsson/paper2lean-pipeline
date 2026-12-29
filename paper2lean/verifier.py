"""Stage 6: Hardened Lean 4.35+ Verification & Anti-Reward-Hacking Gate.

Security architecture (two complementary layers):
  1. Anti-reward-hacking & proof integrity (static + kernel):
     - Strict positive allowlists for `Proofs/` imports, attributes, `set_option` directives,
       and `Specs/` custom notation atoms (`audit_lean_source_text`).
     - Frozen SHA-256 `Specs/` manifest & post-build TOCTOU pinning.
     - Clean rebuild + Lean 4 kernel (`leanchecker` + transitive `Lean.importModules` comparator).
  2. Host RCE isolation for untrusted workspaces / external agents:
     - Enforced at the OS layer via `require_sandbox = true` (Linux `bwrap` with read-only
       workspace & `.lake/packages`, `--unshare-net`, and `--die-with-parent`, or a container/VM).
       Static auditing is defense-in-depth and does not replace OS sandboxing for untrusted code.
"""

from __future__ import annotations

from collections import deque
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import tomllib

from .config import PipelineConfig, validate_extra_kernel_argv
from .formalizer import (
    _sha256_file,
    compute_specs_digests,
    is_reparse_or_escape,
    is_symlink_or_junction,
    safe_write_text,
    verify_specs_manifest,
    verify_workspace_toolchain_file,
)
from .lean_syntax import (
    extract_attribute_blocks,
    extract_imports,
    extract_open_and_namespace_targets,
    extract_set_options,
    has_comment_delimiter_in_string,
    has_hazardous_notation_atom,
    is_official_lean_toolchain,
    is_valid_lean_ident,
    normalize_guillemets,
    strip_lean_comments,
)
from .models import VerificationReport

_FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("FORBIDDEN_SORRY", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("FORBIDDEN_AXIOM", re.compile(r"\baxiom\b")),
    ("FORBIDDEN_NATIVE_DECIDE", re.compile(r"\bnative_decide\b")),
    (
        "FORBIDDEN_INSTANCE",
        re.compile(r"(?:\b(?:local|scoped)?\s*instance\b|\bdefault_instance\b)"),
    ),
    ("FORBIDDEN_UNSAFE", re.compile(r"\bunsafe\b")),
    (
        "FORBIDDEN_IMPLEMENTED_BY",
        re.compile(r"\b(?:implemented_by|csimp|builtin_init|derive_handler|app_unexpander)\b"),
    ),
    ("FORBIDDEN_SKIP_KERNEL", re.compile(r"\bdebug\.(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b")),
    (
        "FORBIDDEN_KERNEL_BYPASS",
        re.compile(
            r"\b(?:MVarId\.assign|Environment\.addDecl|addDecl|addAndCompile|ofReduceBool|ofReduceNat|trustCompiler)\b"
        ),
    ),
    (
        "FORBIDDEN_META_EXEC",
        re.compile(
            r"(?:#[A-Za-z_]\w*|\brun_cmd\b|\brun_tac\b|\brun_elab\b|\brun_meta\b|\bby_elab\b|\bdbg_trace\b"
            r"|\bMacro\.trace\b|\btrace_goal\b|(?<!\.)\btrace\s*\["
            r"|\b(?:m!|f!|println!|reportIssue!|reportDbgIssue!|reportEMatchIssue!)"
            r"|\b(?:throwError|throwErrorAt|throwNamedError|throwNamedErrorAt|"
            r"logInfo|logInfoAt|logWarning|logWarningAt|logNamedWarning|logNamedWarningAt|"
            r"logError|logErrorAt|logNamedError|logNamedErrorAt)\b"
            r"|\binclude_str\b|\binclude_bin\b|\bwarn\.sorry\s+false\b|\btrace\.profiler\.output\b|^\s*module\b|\bdeclare_syntax_cat\b|\bnotation3\b"
            r"|\b(?:binder_predicate|declare_simp_like_tactic|grind_propagator|builtin_grind_propagator|"
            r"register_sym_simp|register_sym_dsimp|set_library_suggestions)\b|\bregister_try\?_tactic\b"
            r"|\bimport\s+(?:(?:all|public|private|meta)\s+)*(?:Lean|Lake|LeanChecker)\b"
            r"|\b(?:open|namespace|with_weak_namespace)\s+(?:[^\n]*\s+)?(?:_root_\.)?(?:IO|Process|FS|Lean|Lake)\b"
            r"|\bLean\.(?:Elab|Meta|MacroM?|PrettyPrinter|Core|Parser|Compiler|Environment)\b"
            r"|\bIO\.(?:Process|FS)\b|\bLake\.proc\b|\bProcess\.(?:spawn|output|run)\b"
            r"|\bFS\.(?:writeFile|readFile|removeFile|createDir|createDirAll|Handle)\b"
            r"|\b(?:builtin_|cbv_|sym_)*(?:elab|elab_rules|command_elab|tactic_elab|term_elab|doElem_elab|"
            r"macro|macro_rules|syntax|initialize|simproc|dsimproc|sevalproc|simproc_decl|dsimproc_decl|"
            r"sym_discharger)\b)",
            re.MULTILINE,
        ),
    ),
]

# Checked inside every balanced `@[...]` and `attribute [...]` block (immune to embedded `]`)
_FORBIDDEN_ATTR_TOKENS: list[tuple[str, re.Pattern[str]]] = [
    ("FORBIDDEN_INSTANCE", re.compile(r"\b(?:default_)?instance\b")),
    (
        "FORBIDDEN_IMPLEMENTED_BY",
        re.compile(
            r"\b(?:builtin_|app_|env_|cbv_|sym_|leading_|trailing_|combinator_|try_|grind_)*"
            r"(?:implemented_by|csimp|init|extern|export|tactic|tactic_elab|term_elab|command_elab|"
            r"doElem_elab|inductive_elab|elab|macro|simproc|dsimproc|sevalproc|discharger|linter|delab|"
            r"derive_handler|unexpander|norm_num|positivity|code_action|tactic_code_action|"
            r"command_code_action|hole_code_action|code_action_provider|widget_module|"
            r"server_rpc_method|formatter|parenthesizer|eval|meta|unused_variables_ignore_fn|"
            r"cpass|frameproc|library_suggestions|quot_precheck|doc_role|doc_command|doc_directive|"
            r"doc_code_block|doc_inline_md|doc_block_md|deferred_doc_check|missing_docs_handler|"
            r"run_parser_attribute_hooks|[A-Za-z0-9_]*_parser|"
            r"(?:builtin)?(?:simprocAttr|sevalprocAttr|cbvSimprocAttr))\b",
            re.IGNORECASE,
        ),
    ),
]

# Strict attribute allowlist enforced on untrusted `Proofs/` files (`enforce_import_allowlist=True`)
_ALLOWED_PROOF_ATTR_NAMES: frozenset[str] = frozenset(
    {
        "simp",
        "ext",
        "grind",
        "inline",
        "noinline",
        "reducible",
        "irreducible",
        "semireducible",
        "specialize",
        "match_pattern",
        "refl",
        "symm",
        "trans",
        "congr",
    }
)
_ATTR_SCOPE_MODIFIERS: frozenset[str] = frozenset({"local", "scoped"})

# Raw-source defense-in-depth (runs WITHOUT trusting comment stripping)
_RAW_HIGH_RISK_RE = re.compile(
    r"(?:debug\.[A-Za-z_]\w*|\btrace\.profiler\.output\b|#[A-Za-z_]\w*"
    r"|\brun_cmd\b|\brun_tac\b|\brun_elab\b|\brun_meta\b|\bby_elab\b|\bdbg_trace\b"
    r"|@\[[^\]]{0,500}\b(?:extern|init|csimp|implemented_by)\b"
    r"|\battribute\s*\[[^\]]{0,500}\b(?:extern|init|csimp|implemented_by)\b"
    r"|\bMacro\.trace\b|\btrace_goal\b|(?<!\.)\btrace\s*\["
    r"|\b(?:m!|f!|println!|reportIssue!|reportDbgIssue!|reportEMatchIssue!)"
    r"|\b(?:throwError|throwErrorAt|throwNamedError|throwNamedErrorAt|"
    r"logInfo|logInfoAt|logWarning|logWarningAt|logNamedWarning|logNamedWarningAt|"
    r"logError|logErrorAt|logNamedError|logNamedErrorAt)\b"
    r"|\binclude_str\b|\binclude_bin\b|\bnative_decide\b|\bsorryAx\b|\bofReduceBool\b|\bofReduceNat\b"
    r"|\btrustCompiler\b|\bimplemented_by\b|\baddAndCompile\b|\bbuiltin_init\b|\bunsafe\b|\bdeclare_syntax_cat\b|\bnotation3\b"
    r"|\b(?:binder_predicate|declare_simp_like_tactic|grind_propagator|builtin_grind_propagator|"
    r"register_sym_simp|register_sym_dsimp|set_library_suggestions)\b|\bregister_try\?_tactic\b"
    r"|\b(?:builtin_|cbv_|sym_)*(?:elab|elab_rules|command_elab|tactic_elab|term_elab|doElem_elab|"
    r"macro|macro_rules|syntax|initialize|simproc|dsimproc|sevalproc|simproc_decl|dsimproc_decl|"
    r"sym_discharger)\b"
    r"|\b(?:open|namespace|with_weak_namespace)\s+(?:[^\n]*\s+)?(?:_root_\.)?(?:IO|Process|FS|Lean|Lake)\b"
    r"|\bLean\.(?:Elab|Meta|MacroM?|PrettyPrinter|Core|Parser|Compiler|Environment)\b"
    r"|\bMVarId\.assign\b|\bEnvironment\.addDecl\b|\bIO\.(?:Process|FS)\b|\bLake\.proc\b"
    r"|\bProcess\.(?:spawn|output|run)\b"
    r"|\bFS\.(?:writeFile|readFile|removeFile|createDir|createDirAll|Handle)\b)"
)

# Custom parser-token registration commands (can desync string/comment lexing via `notation "q\"" => 0`)
_PROOF_NOTATION_CMD_RE = re.compile(
    r"(?<!\.)\b(?:notation|notation3|prefix|infix|infixl|infixr|postfix|declare_syntax_cat)\b"
)

# Strict `set_option` positive allowlist enforced on all audited Lean files
_ALLOWED_SET_OPTION_NAMES: frozenset[str] = frozenset(
    {
        "autoImplicit",
        "relaxedAutoImplicit",
        "maxHeartbeats",
        "maxRecDepth",
        "synthInstance.maxHeartbeats",
        "synthInstance.maxSize",
        "backward.isDefEq.respectTransparency",
    }
)
_ALLOWED_SET_OPTION_PREFIXES: tuple[str, ...] = ("pp.", "linter.")

_FORBIDDEN_OPEN_NS_SEGMENTS: frozenset[str] = frozenset({"IO", "Process", "FS", "Lean", "Lake"})

_DISALLOWED_UNIVERSAL_IMPORTS_LOWER: frozenset[str] = frozenset({"lean", "lake", "leanchecker"})
_DISALLOWED_EXTRA_IMPORT_ROOTS_LOWER: frozenset[str] = frozenset(
    {"lean", "lake", "leanchecker", "specs"}
)

_ALLOWED_PROOF_IMPORT_PREFIXES: tuple[str, ...] = (
    "Specs.Defs",
    "Proofs.",
    "Mathlib",
    "Std",
    "Init",
    "Batteries",
)

# Static Lean 4 kernel comparator (no Python string interpolation -> zero code injection).
_STATIC_NATIVE_COMPARATOR_LEAN = r"""import Lean
open Lean

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private def getStrField (j : Json) (k : String) : IO String :=
  match j.getObjValAs? String k with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"Invalid JSON field `{k}`: {e}"

private def getStrArrayField (j : Json) (k : String) : IO (Array String) :=
  match j.getObjValAs? (Array String) k with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"Invalid JSON array field `{k}`: {e}"

private def getOriginModule? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

private def isLocalWorkspaceMod (m : Name) : Bool :=
  match m.getRoot with
  | `Specs | `Proofs => true
  | _ => false

private inductive SpecConstSnap where
  | external (modName : Name)
  | localConst (info : ConstantInfo)

private def checkLocalConstEq (n : Name) (ciC ciS : ConstantInfo) : IO Unit := do
  if ciC.isUnsafe || ciS.isUnsafe then
    throw <| IO.userError s!"Unsafe constant referenced in specification: {n}"
  if ciC.levelParams != ciS.levelParams || ciC.type != ciS.type then
    throw <| IO.userError s!"Constant type/level mismatch (possible shadowing) for {n}"
  match ciC, ciS with
  | .defnInfo vC, .defnInfo vS =>
    if vC.safety != vS.safety || vC.value != vS.value then
      throw <| IO.userError s!"Definition value/safety mismatch (shadowing) for {n}"
  | .thmInfo _, .thmInfo _ => pure ()
  | .inductInfo vC, .inductInfo vS =>
    if vC.ctors != vS.ctors || vC.all != vS.all || vC.numParams != vS.numParams ||
       vC.numIndices != vS.numIndices || vC.isRec != vS.isRec ||
       vC.isReflexive != vS.isReflexive || vC.isNested != vS.isNested then
      throw <| IO.userError s!"Inductive mismatch for {n}"
  | .ctorInfo vC, .ctorInfo vS =>
    if vC.induct != vS.induct || vC.cidx != vS.cidx ||
       vC.numParams != vS.numParams || vC.numFields != vS.numFields then
      throw <| IO.userError s!"Constructor mismatch for {n}"
  | .recInfo vC, .recInfo vS =>
    let rulesC := vC.rules.map (fun r => (r.ctor, r.nfields, r.rhs))
    let rulesS := vS.rules.map (fun r => (r.ctor, r.nfields, r.rhs))
    if vC.all != vS.all || vC.numParams != vS.numParams || vC.numIndices != vS.numIndices ||
       vC.numMotives != vS.numMotives || vC.numMinors != vS.numMinors ||
       vC.k != vS.k || rulesC != rulesS then
      throw <| IO.userError s!"Recursor mismatch for {n}"
  | .axiomInfo _, .axiomInfo _ => pure ()
  | .quotInfo vC, .quotInfo vS =>
    if vC.kind != vS.kind then
      throw <| IO.userError s!"Quotient kind mismatch for {n}"
  | .opaqueInfo vC, .opaqueInfo vS =>
    if vC.value != vS.value then
      throw <| IO.userError s!"Opaque mismatch for {n}"
  | _, _ =>
    throw <| IO.userError s!"Constant kind mismatch (possible shadowing) for {n}"

private def usedConstsOf (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo _ => ci.type.getUsedConstants
  | .inductInfo v => ci.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => ci.type.getUsedConstants.push v.induct
  | .recInfo v =>
    let rhsConsts := v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
    ci.type.getUsedConstants ++ v.all.toArray ++ rhsConsts
  | .axiomInfo _ => ci.type.getUsedConstants
  | .quotInfo _ => ci.type.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants

private partial def collectChallengeConsts (envC : Environment)
    (queue : List Name) (visited : NameSet) (acc : Array (Name × SpecConstSnap)) :
    IO (NameSet × Array (Name × SpecConstSnap)) := do
  match queue with
  | [] => pure (visited, acc)
  | n :: rest =>
    if visited.contains n then
      collectChallengeConsts envC rest visited acc
    else
      let visited := visited.insert n
      let some ciC := envC.find? n
        | throw <| IO.userError s!"Referenced constant missing in challenge: {n}"
      if ciC.isUnsafe then
        throw <| IO.userError s!"Unsafe constant referenced in specification: {n}"
      match getOriginModule? envC n with
      | some modC =>
        if !isLocalWorkspaceMod modC then
          collectChallengeConsts envC rest visited (acc.push (n, .external modC))
        else
          let nextConsts := usedConstsOf ciC
          collectChallengeConsts envC (nextConsts.toList ++ rest) visited (acc.push (n, .localConst ciC))
      | none =>
        let nextConsts := usedConstsOf ciC
        collectChallengeConsts envC (nextConsts.toList ++ rest) visited (acc.push (n, .localConst ciC))

private def loadChallengeSnapshot (challengeMod : Name) (thmStrs : Array String) :
    IO (Array (Name × List Name × Expr) × Array (Name × SpecConstSnap)) := do
  let envC ← importModules #[{ module := challengeMod }] {} (loadExts := false)
  let mut thmSpecs : Array (Name × List Name × Expr) := #[]
  let mut visited : NameSet := {}
  let mut constSnaps : Array (Name × SpecConstSnap) := #[]
  for thmStr in thmStrs do
    let n := parseName thmStr
    let some ciC := envC.find? n | throw <| IO.userError s!"Missing in challenge: {n}"
    if ciC.isUnsafe then
      throw <| IO.userError s!"Challenge declaration `{n}` is marked unsafe."
    thmSpecs := thmSpecs.push (n, ciC.levelParams, ciC.type)
    let (v', c') ← collectChallengeConsts envC ciC.type.getUsedConstants.toList visited constSnaps
    visited := v'
    constSnaps := c'
  pure (thmSpecs, constSnaps)

private def verifySolutionAgainstSnapshot (solutionMod : Name)
    (thmSpecs : Array (Name × List Name × Expr))
    (constSnaps : Array (Name × SpecConstSnap))
    (permitted : List Name) : IO (List Name) := do
  let envS ← importModules #[{ module := solutionMod }] {} (loadExts := false)
  if !envS.allImportedModuleNames.contains `Specs.Defs then
    throw <| IO.userError "Solution module does not import `Specs.Defs` (definition shadowing risk)."
  for (n, snap) in constSnaps do
    let some ciS := envS.find? n
      | throw <| IO.userError s!"Referenced constant missing in solution: {n}"
    if ciS.isUnsafe then
      throw <| IO.userError s!"Unsafe constant referenced in solution: {n}"
    match snap with
    | .external modC =>
      match getOriginModule? envS n with
      | some modS =>
        if modS != modC then
          throw <| IO.userError s!"Constant origin module mismatch (possible shadowing) for {n}: {modS} vs {modC}"
      | none =>
        throw <| IO.userError s!"Constant shadowed locally in solution: {n}"
    | .localConst ciC =>
      checkLocalConstEq n ciC ciS

  let mut allAxioms : List Name := []
  for (n, lvlsC, tyC) in thmSpecs do
    let some ciS := envS.find? n | throw <| IO.userError s!"Missing in solution: {n}"
    match ciS with
    | .thmInfo _ => pure ()
    | _ => throw <| IO.userError s!"Solution declaration `{n}` is not a kernel theorem (`thmInfo`)."
    if ciS.isUnsafe then
      throw <| IO.userError s!"Solution declaration `{n}` is marked unsafe."
    if lvlsC != ciS.levelParams || tyC != ciS.type then
      throw <| IO.userError s!"Statement mismatch for {n}"
    let (axs, _) ← Core.CoreM.toIO (collectAxioms n) { fileName := "<comparator>", fileMap := default } { env := envS }
    for ax in axs do
      if !allAxioms.contains ax then
        allAxioms := ax :: allAxioms
      if !permitted.contains ax then
        throw <| IO.userError s!"Forbidden axiom {ax} used by {n}"
  pure allAxioms

private def checkSanityAxioms (permitted : List Name) : IO Unit := do
  let envSan ← importModules #[{ module := `Specs.Sanity }] {} (loadExts := false)
  let some modIdx := envSan.getModuleIdx? `Specs.Sanity
    | throw <| IO.userError "Specs.Sanity module index missing in imported environment."
  let declNames := envSan.header.moduleData[modIdx.toNat]!.constNames
  for n in declNames do
    if let some ci := envSan.find? n then
      if ci.isUnsafe then
        throw <| IO.userError s!"Specs.Sanity contains unsafe declaration: {n}"
      let (axs, _) ← Core.CoreM.toIO (collectAxioms n) { fileName := "<sanity>", fileMap := default } { env := envSan }
      for ax in axs do
        if !permitted.contains ax then
          throw <| IO.userError s!"Specs.Sanity declaration `{n}` uses forbidden axiom `{ax}`"

def main (args : List String) : IO Unit := do
  let some cfgPath := args.head?
    | throw <| IO.userError "Usage: _native_comparator.lean <comparator.json> [--check-sanity] [--sanity-only]"
  let checkSanity := args.contains "--check-sanity"
  let sanityOnly := args.contains "--sanity-only"
  let raw ← IO.FS.readFile cfgPath
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"Malformed comparator.json: {e}"
  let permStrs ← getStrArrayField j "permitted_axioms"
  let permitted := permStrs.map parseName |>.toList

  initSearchPath (← findSysroot)
  if sanityOnly then
    checkSanityAxioms permitted
    IO.println "SANITY_OK"
    return ()

  let challengeMod := parseName (← getStrField j "challenge_module")
  let solutionMod := parseName (← getStrField j "solution_module")
  let thmStrs ← getStrArrayField j "theorem_names"
  if challengeMod != `Specs.Challenge || solutionMod != `Proofs.Solution then
    throw <| IO.userError s!"Unexpected challenge/solution modules: {challengeMod} vs {solutionMod}"
  if thmStrs.isEmpty then
    throw <| IO.userError "comparator.json has empty `theorem_names`; refusing vacuous verification."

  -- Load `Specs.Challenge`, `Proofs.Solution`, and `Specs.Sanity` sequentially (never holding
  -- multiple full Mathlib environments in RAM simultaneously).
  let (thmSpecs, constSnaps) ← loadChallengeSnapshot challengeMod thmStrs
  let allAxioms ← verifySolutionAgainstSnapshot solutionMod thmSpecs constSnaps permitted

  if checkSanity then
    checkSanityAxioms permitted

  IO.println ("AXIOMS:" ++ String.intercalate "," (allAxioms.map toString))
  IO.println "COMPARATOR_OK"
"""


def _is_allowed_proof_import(
    mod_name: str, extra_allowed_imports: tuple[str, ...] = ()
) -> bool:
    if not is_valid_lean_ident(mod_name):
        return False
    top_low = mod_name.split(".")[0].lower()
    if top_low in _DISALLOWED_UNIVERSAL_IMPORTS_LOWER:
        return False
    # Never allow `Specs.Challenge` / `Specs.Sanity` / `Specs.Defs.*` / arbitrary `Specs.*` (case-insensitive)
    if top_low == "specs" and mod_name != "Specs.Defs":
        return False
    safe_extra = tuple(
        p
        for p in extra_allowed_imports
        if p and p.strip().split(".")[0].lower() not in _DISALLOWED_EXTRA_IMPORT_ROOTS_LOWER
    )
    allowed = _ALLOWED_PROOF_IMPORT_PREFIXES + safe_extra
    return any(
        mod_name == pref.rstrip(".")
        or mod_name.startswith(pref if pref.endswith(".") else f"{pref}.")
        for pref in allowed
        if pref
    )


def extract_frozen_require_import_prefixes(project_dir: Path) -> tuple[str, ...]:
    """Derive safe Lean import prefixes strictly from `[[require]]` names in frozen `lakefile.toml`.

    Never reads unfrozen external files outside `project_dir` and never admits `Specs` or meta roots.
    """
    lf = project_dir / "lakefile.toml"
    if not lf.is_file() or is_reparse_or_escape(lf, project_dir):
        return ()
    try:
        raw = tomllib.loads(lf.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        return ()

    reqs = raw.get("require")
    if not isinstance(reqs, list):
        return ()

    prefixes: list[str] = []
    seen: set[str] = set()

    def _add(cand: str) -> None:
        c = cand.strip().rstrip(".")
        if not c or c in seen or not is_valid_lean_ident(c):
            return
        if c.split(".")[0].lower() in _DISALLOWED_EXTRA_IMPORT_ROOTS_LOWER:
            return
        seen.add(c)
        prefixes.append(c)

    for req in reqs:
        if not isinstance(req, dict):
            continue
        name = req.get("name")
        if isinstance(name, str) and name.strip():
            _add(name)
            _add(name[0].upper() + name[1:])
    return tuple(prefixes)


def audit_lean_source_text(
    raw: str,
    label: str,
    exempt_codes: set[str] | None = None,
    enforce_import_allowlist: bool = False,
    extra_allowed_imports: tuple[str, ...] = (),
) -> list[str]:
    """Single source of truth for static anti-reward-hacking & RCE checks on Lean 4 source."""
    skip = exempt_codes or set()
    violations: list[str] = []
    cleaned = normalize_guillemets(strip_lean_comments(raw))

    # 1. Token/keyword patterns on comment-stripped & guillemet-normalized code
    for code, pattern in _FORBIDDEN_PATTERNS:
        if code in skip:
            continue
        if pattern.search(cleaned):
            violations.append(f"{code} detected in {label}")

    # 2. Balanced `@[...]` / `attribute [...]` scanner:
    #    - Check `_FORBIDDEN_ATTR_TOKENS` on BOTH comment-stripped and raw source (defense-in-depth).
    #    - Enforce strict `_ALLOWED_PROOF_ATTR_NAMES` on comment-stripped blocks (avoiding false positives
    #      on benign `@[/- note -/ simp]` comments while still rejecting all unknown proof attributes).
    stripped_attr_blocks = extract_attribute_blocks(raw, strip_comments=True)
    raw_attr_blocks = extract_attribute_blocks(raw, strip_comments=False)
    seen_attrs: set[str] = set()
    for attr_block in stripped_attr_blocks + raw_attr_blocks:
        norm_attr = normalize_guillemets(attr_block)
        if norm_attr in seen_attrs:
            continue
        seen_attrs.add(norm_attr)
        for code, pattern in _FORBIDDEN_ATTR_TOKENS:
            if code in skip:
                continue
            if pattern.search(norm_attr):
                violations.append(f"{code} (attribute) detected in {label}")

    if enforce_import_allowlist and "FORBIDDEN_IMPLEMENTED_BY" not in skip:
        seen_allow_attrs: set[str] = set()
        for attr_block in stripped_attr_blocks:
            norm_attr = normalize_guillemets(attr_block)
            if norm_attr in seen_allow_attrs:
                continue
            seen_allow_attrs.add(norm_attr)
            # Strict attribute allowlist in untrusted `Proofs/` files (split at depth-0 commas only)
            attr_items: list[str] = []
            cur_buf: list[str] = []
            adepth = 0
            in_str = False
            esc = False
            for ch in norm_attr:
                if in_str:
                    cur_buf.append(ch)
                    if esc:
                        esc = False
                    elif ch == "\\":
                        esc = True
                    elif ch == '"':
                        in_str = False
                    continue
                if ch == '"':
                    in_str = True
                    cur_buf.append(ch)
                elif ch in "({[":
                    adepth += 1
                    cur_buf.append(ch)
                elif ch in ")}]":
                    adepth = max(0, adepth - 1)
                    cur_buf.append(ch)
                elif ch == "," and adepth == 0:
                    attr_items.append("".join(cur_buf))
                    cur_buf = []
                else:
                    cur_buf.append(ch)
            if cur_buf:
                attr_items.append("".join(cur_buf))

            for item in attr_items:
                toks = [t for t in item.strip().lstrip("-").split() if t]
                if not toks:
                    continue
                while len(toks) > 1 and toks[0] in _ATTR_SCOPE_MODIFIERS:
                    toks = toks[1:]
                head_attr = re.split(r"[\(\[\{]", toks[0], maxsplit=1)[0]
                if head_attr not in _ALLOWED_PROOF_ATTR_NAMES:
                    violations.append(
                        f"FORBIDDEN_PROOF_ATTR (`{head_attr}`) detected in {label}"
                    )

    # 3. Defense-in-depth raw checks: comment delimiters inside strings, high-risk raw meta tokens,
    #    and parser-token notation commands (defeats `notation "q\"" => 0` lexer desync)
    raw_norm = normalize_guillemets(raw)
    if "RAW_COMMENT_IN_STRING" not in skip and has_comment_delimiter_in_string(raw):
        violations.append(f"RAW_COMMENT_IN_STRING detected in {label}")
    if "RAW_HIGH_RISK_META" not in skip and _RAW_HIGH_RISK_RE.search(raw_norm):
        violations.append(f"RAW_HIGH_RISK_META detected in {label}")
    if "FORBIDDEN_META_EXEC" not in skip:
        if enforce_import_allowlist and (
            _PROOF_NOTATION_CMD_RE.search(cleaned) or _PROOF_NOTATION_CMD_RE.search(raw_norm)
        ):
            violations.append(f"FORBIDDEN_META_EXEC (custom notation in proof) detected in {label}")
        elif has_hazardous_notation_atom(raw, strip_comments=True) or has_hazardous_notation_atom(
            raw, strip_comments=False
        ):
            violations.append(f"FORBIDDEN_META_EXEC (lexer-hazard notation atom) detected in {label}")

    # 4. Lexer-aware open/namespace & strict `set_option` allowlist checks
    if "FORBIDDEN_META_EXEC" not in skip:
        for target in extract_open_and_namespace_targets(raw):
            segs = [seg for seg in target.split(".") if seg]
            if any(seg in _FORBIDDEN_OPEN_NS_SEGMENTS for seg in segs):
                violations.append(
                    f"FORBIDDEN_META_EXEC (open/namespace `{target}`) detected in {label}"
                )
        for opt_name, opt_val in extract_set_options(raw):
            if opt_name not in _ALLOWED_SET_OPTION_NAMES and not opt_name.startswith(
                _ALLOWED_SET_OPTION_PREFIXES
            ):
                violations.append(
                    f"FORBIDDEN_SET_OPTION (`set_option {opt_name}`) detected in {label}"
                )
            elif opt_name in {
                "autoImplicit",
                "relaxedAutoImplicit",
            } and opt_val != "false":
                violations.append(
                    f"FORBIDDEN_SET_OPTION (`set_option {opt_name} {opt_val}`) detected in {label}"
                )

    # 5. Lexer-aware import checks: always ban Lean/Lake/LeanChecker & invalid path segments;
    #    enforce strict allowlist in `Proofs/`
    for mod in extract_imports(raw):
        if not is_valid_lean_ident(mod):
            violations.append(f"DISALLOWED_IMPORT (`{mod}`) detected in {label}")
        elif mod.split(".")[0].lower() in _DISALLOWED_UNIVERSAL_IMPORTS_LOWER:
            violations.append(f"FORBIDDEN_META_EXEC (import `{mod}`) detected in {label}")
        elif enforce_import_allowlist and not _is_allowed_proof_import(mod, extra_allowed_imports):
            violations.append(f"DISALLOWED_IMPORT (`{mod}`) detected in {label}")

    return violations


def static_anti_cheat_audit(
    solution_files: list[Path],
    exempt_codes: set[str] | None = None,
    enforce_import_allowlist: bool = False,
    extra_allowed_imports: tuple[str, ...] = (),
) -> list[str]:
    """Scan Lean files for reward-hacking vectors using `audit_lean_source_text`."""
    violations: list[str] = []
    for path in solution_files:
        if not path.is_file():
            violations.append(f"UNEXPECTED_NON_FILE: {path.name} is not a regular file")
            continue
        try:
            raw = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            violations.append(f"READ_ERROR: could not read {path.name} as UTF-8: {exc}")
            continue
        violations.extend(
            audit_lean_source_text(
                raw,
                path.name,
                exempt_codes=exempt_codes,
                enforce_import_allowlist=enforce_import_allowlist,
                extra_allowed_imports=extra_allowed_imports,
            )
        )
    return violations


_ALLOWED_LAKE_SUBDIRS: frozenset[str] = frozenset(
    {"build", "packages", "config", "p2l_exports", "p2l_probes", "p2l_prompts", "cache"}
)


def _check_lake_dir_safe(project_dir: Path) -> list[str]:
    """Fail-closed check that `.lake` and its subdirectories are not symlinks/junctions and contain
    no unexpected hidden directories (e.g. `.lake/evil` or `.lake/shadow`)."""
    violations: list[str] = []
    lake_dir = project_dir / ".lake"
    if is_reparse_or_escape(lake_dir, project_dir):
        violations.append("FORBIDDEN_SYMLINK: top-level `.lake` directory must not be a symlink or junction.")
        return violations
    if lake_dir.exists():
        for sub_name in ("build", "packages", "p2l_exports", "p2l_probes", "p2l_prompts"):
            sub = lake_dir / sub_name
            if is_reparse_or_escape(sub, lake_dir):
                violations.append(
                    f"FORBIDDEN_SYMLINK: `.lake/{sub_name}` must not be a symlink or junction."
                )
        try:
            for entry in sorted(lake_dir.iterdir(), key=lambda p: p.name):
                if is_reparse_or_escape(entry, lake_dir):
                    violations.append(
                        f"FORBIDDEN_SYMLINK: `.lake/{entry.name}` must not be a symlink or junction."
                    )
                elif entry.is_dir() and entry.name not in _ALLOWED_LAKE_SUBDIRS:
                    violations.append(
                        f"UNEXPECTED_LAKE_DIR: unexpected directory `.lake/{entry.name}` rejected."
                    )
                elif not entry.is_dir():
                    if entry.name.lower().endswith(".lean"):
                        violations.append(
                            f"UNEXPECTED_LAKE_LEAN_FILE: unexpected Lean file `.lake/{entry.name}` rejected."
                        )
                    else:
                        violations.append(
                            f"UNEXPECTED_LAKE_FILE: unexpected file `.lake/{entry.name}` rejected "
                            "(e.g. `.lake/package-overrides.json` is forbidden)."
                        )
        except OSError as exc:
            violations.append(f"LAKE_DIR_READ_ERROR: {exc}")
        for sub_clean in ("cache", "config"):
            sub_p = lake_dir / sub_clean
            if sub_p.is_dir() and not is_reparse_or_escape(sub_p, lake_dir):
                for dp_str, dnames, fnames in os.walk(sub_p, followlinks=False):
                    dp = Path(dp_str)
                    kept_d: list[str] = []
                    for d in sorted(dnames):
                        cand_d = dp / d
                        if is_reparse_or_escape(cand_d, dp):
                            violations.append(
                                f"FORBIDDEN_SYMLINK: `.lake/{cand_d.relative_to(lake_dir)}` must not be a symlink/junction."
                            )
                        else:
                            kept_d.append(d)
                    dnames[:] = kept_d
                    for fn in sorted(fnames):
                        fp = dp / fn
                        if is_symlink_or_junction(fp):
                            violations.append(
                                f"FORBIDDEN_SYMLINK: `.lake/{fp.relative_to(lake_dir)}` must not be a symlink."
                            )
                        elif fn.lower().endswith(".lean"):
                            violations.append(
                                f"UNEXPECTED_LAKE_LEAN_FILE: unexpected Lean file `.lake/{fp.relative_to(lake_dir)}` rejected."
                            )
        comp_script = lake_dir / "p2l_exports" / "_native_comparator.lean"
        if is_reparse_or_escape(comp_script, lake_dir / "p2l_exports"):
            violations.append(
                "FORBIDDEN_SYMLINK: `.lake/p2l_exports/_native_comparator.lean` must not be a symlink."
            )
    return violations


def _audit_entire_workspace(
    project_dir: Path,
    extra_allowed_imports: tuple[str, ...] = (),
) -> list[str]:
    """Audit EVERY `.lean` file in the workspace (excluding top-level `.lake/`) and fail-closed
    reject any symlink (file or directory) or path escaping `project_dir`."""
    violations: list[str] = _check_lake_dir_safe(project_dir)
    root_resolved = project_dir.resolve()
    audited_lean_files: list[tuple[Path, Path]] = []
    audited_proof_modules: set[str] = set()

    for dirpath_str, dirnames, filenames in os.walk(project_dir, followlinks=False):
        dirpath = Path(dirpath_str)
        # Prune ONLY the top-level `.lake` directory; audit nested `Proofs/.lake/` etc.
        if dirpath == project_dir:
            dirnames[:] = [d for d in sorted(dirnames) if d != ".lake"]
        else:
            dirnames.sort()

        for dname in list(dirnames):
            dpath = dirpath / dname
            rel = dpath.relative_to(project_dir)
            if is_reparse_or_escape(dpath, dirpath):
                violations.append(f"FORBIDDEN_SYMLINK: directory symlink/junction `{rel}` rejected.")
                dirnames.remove(dname)
            elif dname.lower().endswith(".lean"):
                violations.append(f"UNEXPECTED_LEAN_DIRECTORY: `{rel}`")

        for fname in sorted(filenames):
            fpath = dirpath / fname
            rel = fpath.relative_to(project_dir)
            if is_symlink_or_junction(fpath):
                violations.append(f"FORBIDDEN_SYMLINK: file symlink `{rel}` rejected.")
                continue
            try:
                if not fpath.resolve().is_relative_to(root_resolved):
                    violations.append(f"PATH_ESCAPE: `{rel}` resolves outside workspace.")
                    continue
            except OSError:
                violations.append(f"PATH_ERROR: could not resolve `{rel}`.")
                continue
            if not fname.lower().endswith(".lean"):
                continue

            audited_lean_files.append((fpath, rel))
            rel_parts = rel.parts
            rel_lower = tuple(p.lower() for p in rel_parts)
            if rel_lower == ("proofs.lean",):
                audited_proof_modules.add("Proofs")
            elif rel_lower[0] == "proofs":
                audited_proof_modules.add(".".join(rel.with_suffix("").parts))

            if rel_lower == ("specs", "challenge.lean"):
                violations.extend(static_anti_cheat_audit([fpath], exempt_codes={"FORBIDDEN_SORRY"}))
            elif rel_lower == ("specs", "defs.lean"):
                violations.extend(
                    static_anti_cheat_audit([fpath], exempt_codes={"FORBIDDEN_INSTANCE"})
                )
            elif rel_lower == ("specs.lean",):
                violations.extend(static_anti_cheat_audit([fpath]))
            else:
                # Enforce strict import allowlist on all non-Specs `.lean` files (case-insensitive)
                is_specs = rel_lower[0] == "specs"
                violations.extend(
                    static_anti_cheat_audit(
                        [fpath],
                        enforce_import_allowlist=(not is_specs),
                        extra_allowed_imports=extra_allowed_imports,
                    )
                )

    # Reject phantom `import Proofs` / `import Proofs.<Sub>` that have no audited workspace `.lean` source
    # (defeats precompiled `.olean` smuggling via `.lake/packages/<pkg>/.lake/build/lib/lean/Proofs/...`)
    for fpath, rel in audited_lean_files:
        try:
            raw_src = fpath.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        for mod in extract_imports(raw_src):
            if mod.split(".")[0].lower() == "proofs" and mod not in audited_proof_modules:
                violations.append(
                    f"PHANTOM_PROOF_IMPORT: `{mod}` imported in `{rel.as_posix()}` has no audited workspace `.lean` source file."
                )
    return violations


def _force_remove_readonly(func, path: str, _exc: object) -> None:
    if is_symlink_or_junction(Path(path)):
        raise PermissionError(f"Refusing to chmod symlink/junction: {path}")
    os.chmod(path, stat.S_IWRITE | stat.S_IREAD)
    func(path)


def _scan_dir_for_reparse_points(root_dir: Path, label_prefix: str) -> list[str]:
    """Recursively detect any symlink or Windows NTFS junction under `root_dir` without following links."""
    violations: list[str] = []
    if not root_dir.exists():
        return violations
    for dirpath_str, dirnames, filenames in os.walk(root_dir, followlinks=False):
        dirpath = Path(dirpath_str)
        kept: list[str] = []
        for d in sorted(dirnames):
            dp = dirpath / d
            if is_reparse_or_escape(dp, dirpath):
                violations.append(
                    f"FORBIDDEN_SYMLINK: `{label_prefix}/{dp.relative_to(root_dir)}` must not be a symlink or junction."
                )
            else:
                kept.append(d)
        dirnames[:] = kept
        for fname in sorted(filenames):
            fp = dirpath / fname
            if is_symlink_or_junction(fp):
                violations.append(
                    f"FORBIDDEN_SYMLINK: `{label_prefix}/{fp.relative_to(root_dir)}` must not be a symlink."
                )
    return violations


def _has_reparse_prefix(base_dir: Path, rel_parts: tuple[str, ...]) -> bool:
    """True if any component along `base_dir / rel_parts[0] / ...` is a symlink/junction/escape."""
    cur = base_dir
    for part in rel_parts:
        nxt = cur / part
        if not nxt.exists() and not is_symlink_or_junction(nxt):
            return False
        if is_reparse_or_escape(nxt, cur):
            return True
        cur = nxt
    return False


def _collect_local_require_dep_map(project_dir: Path) -> dict[str, Path]:
    """Breadth-first collect `{require_name: resolved_dir}` for external local `path` `[[require]]` deps.

    Matches Lake v4.37's `Resolve.lean` precedence: reverse-order (`foldrM` / `.reverse`) per
    package with exact case-sensitive `Lean.Name` equality so shallower/later-listed requires win.
    """
    proj_resolved = project_dir.resolve()
    visited_dirs: set[Path] = {proj_resolved}
    seen_names_exact: set[str] = set()
    by_name: dict[str, Path] = {}
    queue: deque[Path] = deque([project_dir])

    while queue:
        pkg_dir = queue.popleft()
        lf = pkg_dir / "lakefile.toml"
        if is_reparse_or_escape(lf, pkg_dir) or not lf.is_file():
            continue
        try:
            raw = tomllib.loads(lf.read_text(encoding="utf-8"))
        except (OSError, tomllib.TOMLDecodeError):
            continue
        reqs = raw.get("require") if isinstance(raw, dict) else None
        if not isinstance(reqs, list):
            continue
        for req in reversed(reqs):
            if not isinstance(req, dict):
                continue
            rname = req.get("name")
            rpath = req.get("path")
            if (
                not _is_safe_lake_token(rname)
                or str(rname).lower() == "mathlib"
                or not isinstance(rpath, str)
                or not rpath.strip()
            ):
                continue
            rname_str = str(rname)
            if rname_str in seen_names_exact:
                continue
            raw_p = Path(rpath)
            dep_path = (pkg_dir / raw_p) if not raw_p.is_absolute() else raw_p
            if is_symlink_or_junction(dep_path):
                continue
            try:
                dep_resolved = dep_path.resolve()
            except OSError:
                continue
            if dep_resolved == proj_resolved or dep_resolved.is_relative_to(proj_resolved):
                continue
            if not dep_resolved.is_dir():
                continue
            seen_names_exact.add(rname_str)
            by_name[rname_str] = dep_resolved
            if dep_resolved not in visited_dirs:
                visited_dirs.add(dep_resolved)
                queue.append(dep_resolved)

    return by_name


def _collect_local_require_dep_dirs(project_dir: Path) -> list[Path]:
    """Recursively collect deduplicated resolved external local `path` `[[require]]` dependency roots."""
    return list(dict.fromkeys(_collect_local_require_dep_map(project_dir).values()))


def _lakefile_declares_official_mathlib(pkg_dir: Path) -> bool:
    """True if `pkg_dir/lakefile.toml` declares the official `leanprover-community/mathlib` require."""
    lf = pkg_dir / "lakefile.toml"
    if not lf.is_file() or is_reparse_or_escape(lf, pkg_dir):
        return False
    try:
        raw = tomllib.loads(lf.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        return False
    reqs = raw.get("require") if isinstance(raw, dict) else None
    if not isinstance(reqs, list):
        return False
    for r in reqs:
        if (
            isinstance(r, dict)
            and r.get("name") == "mathlib"
            and set(r.keys()) == {"name", "scope", "rev"}
            and r.get("scope") == "leanprover-community"
            and _is_safe_lake_token(r.get("rev"))
        ):
            return True
    return False


def _workspace_declares_mathlib_transitively(project_dir: Path) -> bool:
    """True if root `lakefile.toml` or any audited local `path` dependency declares official `mathlib`."""
    if _lakefile_declares_official_mathlib(project_dir):
        return True
    return any(
        _lakefile_declares_official_mathlib(dep_dir)
        for dep_dir in _collect_local_require_dep_dirs(project_dir)
    )


def _purge_build_dir_safely(build_dir: Path, label: str) -> list[str]:
    if not build_dir.exists():
        return []
    nested_links = _scan_dir_for_reparse_points(build_dir, label)
    if nested_links:
        return nested_links
    try:
        if sys.version_info >= (3, 12):
            shutil.rmtree(build_dir, onexc=_force_remove_readonly)
        else:
            shutil.rmtree(build_dir, onerror=_force_remove_readonly)
    except OSError as exc:
        return [f"CLEAN_BUILD_FAILED: could not purge `{label}`: {exc}"]
    if build_dir.exists():
        return [f"CLEAN_BUILD_FAILED: `{label}` still exists after purge."]
    return []


def _clean_local_build_artifacts(project_dir: Path) -> list[str]:
    """Fail-closed purge of `.lake/{build,config,cache}` AND every local `path` `[[require]]`
    dependency's `.lake/{build,config,cache}` (preventing precompiled `lakefile.olean` / cache
    poisoning while preserving sibling `.lake/packages/`)."""
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        return lake_viols
    for sub_name in ("build", "config", "cache"):
        errs = _purge_build_dir_safely(project_dir / ".lake" / sub_name, f".lake/{sub_name}")
        if errs:
            return errs
    for dep_dir in _collect_local_require_dep_dirs(project_dir):
        dep_lake = dep_dir / ".lake"
        if is_reparse_or_escape(dep_lake, dep_dir):
            return [f"FORBIDDEN_SYMLINK: local dependency `{dep_dir.name}` `.lake` is a symlink/junction."]
        for sub_name in ("build", "config", "cache"):
            dep_sub = dep_lake / sub_name
            if is_reparse_or_escape(dep_sub, dep_lake):
                return [
                    f"FORBIDDEN_SYMLINK: local dependency `{dep_dir.name}` `.lake/{sub_name}` is a symlink/junction."
                ]
            dep_errs = _purge_build_dir_safely(dep_sub, f"{dep_dir.name}/.lake/{sub_name}")
            if dep_errs:
                return dep_errs
    return []


def _discover_local_lean_modules(project_dir: Path) -> list[str]:
    mods: list[str] = []
    for root_name in ("Specs", "Proofs"):
        sub = project_dir / root_name
        if not sub.exists() or is_reparse_or_escape(sub, project_dir):
            continue
        for dirpath_str, dirnames, filenames in os.walk(sub, followlinks=False):
            dirpath = Path(dirpath_str)
            dirnames[:] = [d for d in sorted(dirnames) if not is_reparse_or_escape(dirpath / d, dirpath)]
            for fname in sorted(filenames):
                if not fname.lower().endswith(".lean"):
                    continue
                p = dirpath / fname
                if is_symlink_or_junction(p) or not p.is_file():
                    continue
                rel = p.relative_to(project_dir).with_suffix("")
                mod_name = ".".join(rel.parts)
                if mod_name == "Specs.Challenge":
                    continue
                mods.append(mod_name)
    return mods


def _lake_cmd(
    config: PipelineConfig,
    *args: str,
    forbidden_root: Path | None = None,
    allow_mock_fallback: bool = False,
) -> list[str]:
    """Build a fully-qualified `elan run <toolchain> lake ...` or `lake ...` command from explicit PATH.

    Never returns bare `elan`/`lake` on real runs (prevents Windows CWD binary hijack when verifying
    an untrusted workspace). `allow_mock_fallback=True` is reserved strictly for unit tests that
    monkeypatch `subprocess.run` on CI hosts without Lean installed.
    """
    if not is_official_lean_toolchain(config.lean_toolchain):
        raise ValueError(f"Refusing non-official lean_toolchain: {config.lean_toolchain!r}")
    elan_bin = _resolve_binary_on_explicit_path("elan", forbidden_root)
    if elan_bin is not None:
        return [str(elan_bin), "run", config.lean_toolchain, "lake", *args]
    lake_bin = _resolve_binary_on_explicit_path("lake", forbidden_root)
    if lake_bin is not None:
        return [str(lake_bin), *args]
    if allow_mock_fallback:
        return ["lake", *args]
    raise FileNotFoundError(
        "Neither `elan` nor `lake` found on explicit PATH (CWD/workspace binaries are ignored)."
    )


def _resolve_bwrap_binary(forbidden_root: Path | None = None) -> Path | None:
    """Resolve Linux `bwrap` strictly from explicit absolute PATH (never Windows, never CWD/workspace)."""
    if os.name == "nt":
        return None
    raw = os.environ.get("COMPARATOR_BWRAP", "bwrap").strip()
    if not raw:
        return None
    if "/" in raw or "\\" in raw or ":" in raw:
        p = Path(raw)
        if not p.is_absolute() or not p.is_file() or not os.access(p, os.X_OK):
            return None
        try:
            p_res = p.resolve()
            if forbidden_root is not None:
                f_res = forbidden_root.resolve()
                if p_res == f_res or p_res.is_relative_to(f_res):
                    return None
        except OSError:
            return None
        return p
    return _resolve_binary_on_explicit_path(raw, forbidden_root=forbidden_root)


def _resolve_cli_executable(
    exe: str,
    forbidden_root: Path | None = None,
    allow_mock_fallback: bool = False,
) -> str:
    """Resolve a bare `cli_command[0]` strictly from explicit PATH (never Windows CWD/workspace)."""
    if "/" in exe or "\\" in exe or ":" in exe:
        return exe
    resolved = _resolve_binary_on_explicit_path(exe, forbidden_root=forbidden_root)
    if resolved is not None:
        return str(resolved)
    if allow_mock_fallback:
        return exe
    raise FileNotFoundError(
        f"Configured CLI executable `{exe}` not found on explicit PATH (CWD/workspace binaries are ignored)."
    )


def _maybe_sandbox_cmd(
    cmd: list[str],
    project_dir: Path,
    use_bwrap: bool,
    writable_local_deps: bool = False,
    ro_lake: bool = False,
) -> list[str]:
    """Wrap command in Linux `bwrap` (read-only root, project_dir, & `.lake/packages`, writable `.lake`, no network).

    Set `writable_local_deps=True` ONLY for `lake build` invocations that need to compile audited
    local `path` `[[require]]` dependencies; read-only probes/checkers keep `<dep>/.lake` read-only.
    Set `ro_lake=True` for read-only checkers/external kernels so `.lake` is mounted `--ro-bind`.
    """
    if not use_bwrap:
        return cmd
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        raise ValueError(f"Refusing to sandbox unsafe `.lake` directory: {'; '.join(lake_viols)}")
    bwrap_path = _resolve_bwrap_binary(project_dir)
    if bwrap_path is None:
        raise FileNotFoundError(
            "Linux `bwrap` not found on explicit PATH (CWD/workspace binaries are ignored)."
        )
    bwrap = str(bwrap_path)
    proj_resolved = str(project_dir.resolve())
    lake_dir = str((project_dir / ".lake").resolve())
    packages_dir = project_dir / ".lake" / "packages"
    lake_bind_flag = "--ro-bind" if ro_lake else "--bind"
    local_dep_dirs = sorted(
        _collect_local_require_dep_dirs(project_dir),
        key=lambda d: len(d.parts),
    )
    bwrap_args = [
        bwrap,
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--tmpfs",
        "/tmp",
    ]
    # Unconditionally re-expose audited local `path` dependencies read-only AFTER `--tmpfs /tmp`
    # and BEFORE `project_dir`, so deps living under `/tmp` remain visible to both `lake build`
    # and read-only probes/checkers while never masking `project_dir/.lake`.
    for dep_dir in local_dep_dirs:
        dep_resolved = str(dep_dir.resolve())
        bwrap_args.extend(["--ro-bind", dep_resolved, dep_resolved])
    bwrap_args.extend(
        [
            "--ro-bind",
            proj_resolved,
            proj_resolved,
            lake_bind_flag,
            lake_dir,
            lake_dir,
        ]
    )
    if packages_dir.is_dir() and not is_reparse_or_escape(packages_dir, project_dir / ".lake"):
        pkg_resolved = str(packages_dir.resolve())
        bwrap_args.extend(["--ro-bind", pkg_resolved, pkg_resolved])
    if writable_local_deps:
        # Bind each audited local `path` dependency's `<dep>/.lake` writable so `lake build` can
        # emit freshly compiled `.olean`s inside `bwrap` while `<dep>` sources AND `<dep>/.lake/packages`
        # remain read-only.
        for dep_dir in local_dep_dirs:
            dep_lake = dep_dir / ".lake"
            if is_reparse_or_escape(dep_lake, dep_dir):
                raise ValueError(
                    f"Refusing to sandbox unsafe local dependency `.lake` directory: {dep_lake}"
                )
            dep_lake.mkdir(exist_ok=True)
            dep_lake_resolved = str(dep_lake.resolve())
            bwrap_args.extend(["--bind", dep_lake_resolved, dep_lake_resolved])
            dep_pkgs = dep_lake / "packages"
            if dep_pkgs.is_dir() and not is_reparse_or_escape(dep_pkgs, dep_lake):
                dep_pkgs_resolved = str(dep_pkgs.resolve())
                bwrap_args.extend(["--ro-bind", dep_pkgs_resolved, dep_pkgs_resolved])
    bwrap_args.extend(["--unshare-net", "--die-with-parent", "--", *cmd])
    return bwrap_args


def _run_subprocess(
    cmd: list[str],
    cwd: Path,
    timeout: int,
    stdin_text: str | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str]:
    popen_kwargs: dict = {
        "cwd": cwd,
        "stdin": subprocess.PIPE if stdin_text is not None else None,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
        "encoding": "utf-8",
        "errors": "replace",
    }
    if env is not None:
        popen_kwargs["env"] = env
    if os.name != "nt":
        popen_kwargs["start_new_session"] = True
    try:
        proc = subprocess.Popen(cmd, **popen_kwargs)
    except OSError as exc:
        return 127, "", f"Failed to execute {' '.join(cmd)}: {exc}"
    try:
        out, err = proc.communicate(input=stdin_text, timeout=timeout)
        return proc.returncode or 0, out, err
    except subprocess.TimeoutExpired:
        if os.name == "nt":
            taskkill_exe = (
                Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "taskkill.exe"
            )
            if taskkill_exe.is_file():
                subprocess.run(
                    [str(taskkill_exe), "/F", "/T", "/PID", str(proc.pid)],
                    capture_output=True,
                    check=False,
                )
            else:
                proc.kill()
        else:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except OSError:
                proc.kill()
        try:
            proc.communicate(timeout=5)
        except Exception:
            pass
        return 124, "", f"Command timed out after {timeout}s: {' '.join(cmd)}"


def _run_subprocess_bytes(
    cmd: list[str],
    cwd: Path,
    timeout: int,
    env: dict[str, str] | None = None,
) -> tuple[int, bytes, bytes]:
    popen_kwargs: dict = {
        "cwd": cwd,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
    }
    if env is not None:
        popen_kwargs["env"] = env
    if os.name != "nt":
        popen_kwargs["start_new_session"] = True
    try:
        proc = subprocess.Popen(cmd, **popen_kwargs)
    except OSError as exc:
        return 127, b"", f"Failed to execute {' '.join(cmd)}: {exc}".encode("utf-8", errors="replace")
    try:
        out, err = proc.communicate(timeout=timeout)
        return proc.returncode or 0, out, err
    except subprocess.TimeoutExpired:
        if os.name == "nt":
            taskkill_exe = (
                Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "taskkill.exe"
            )
            if taskkill_exe.is_file():
                subprocess.run(
                    [str(taskkill_exe), "/F", "/T", "/PID", str(proc.pid)],
                    capture_output=True,
                    check=False,
                )
            else:
                proc.kill()
        else:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except OSError:
                proc.kill()
        try:
            proc.communicate(timeout=5)
        except Exception:
            pass
        return 124, b"", f"Command timed out after {timeout}s".encode("utf-8", errors="replace")


_ORIG_SUBPROCESS_RUN_VERIFIER = subprocess.run
_TOOLCHAIN_BIN_CACHE: dict[str, Path | None] = {}
_TOOLCHAIN_BIN_LOCK = threading.Lock()
_COMPARATOR_BUILD_LOCK = threading.Lock()
_COMPARATOR_BIN_CACHE: dict[str, Path | None] = {}


def _resolve_toolchain_bin_dir(config: PipelineConfig, forbidden_root: Path) -> Path | None:
    """Resolve `<lean-sysroot>/bin` for the configured official toolchain (outside `forbidden_root`)."""
    if not is_official_lean_toolchain(config.lean_toolchain):
        return None
    tc_key = f"{config.lean_toolchain}|{os.environ.get('PATH', '')}"
    cached_hit = False
    bin_dir: Path | None = None
    with _TOOLCHAIN_BIN_LOCK:
        if tc_key in _TOOLCHAIN_BIN_CACHE:
            cached_hit = True
            bin_dir = _TOOLCHAIN_BIN_CACHE[tc_key]
    if not cached_hit:
        elan_bin = _resolve_binary_on_explicit_path("elan", forbidden_root)
        if elan_bin is not None:
            cmd = [str(elan_bin), "run", config.lean_toolchain, "lean", "--print-prefix"]
        else:
            lean_bin = _resolve_binary_on_explicit_path("lean", forbidden_root)
            if lean_bin is None:
                return None
            cmd = [str(lean_bin), "--print-prefix"]
        rc, out, _err = _run_subprocess(cmd, Path(tempfile.gettempdir()), timeout=30)
        if rc == 0 and out.strip():
            prefix_line = out.strip().splitlines()[-1].strip()
            cand = Path(prefix_line) / "bin"
            if cand.is_absolute() and cand.is_dir():
                bin_dir = cand
        with _TOOLCHAIN_BIN_LOCK:
            if len(_TOOLCHAIN_BIN_CACHE) >= 16:
                _TOOLCHAIN_BIN_CACHE.clear()
            _TOOLCHAIN_BIN_CACHE[tc_key] = bin_dir
    if bin_dir is None or not bin_dir.is_dir():
        return None
    try:
        bin_res = bin_dir.resolve()
        forbidden_res = forbidden_root.resolve()
    except OSError:
        return None
    if bin_res == forbidden_res or bin_res.is_relative_to(forbidden_res):
        return None
    return bin_res


def _get_or_build_comparator_binary(config: PipelineConfig, forbidden_root: Path) -> Path | None:
    """Compile `_STATIC_NATIVE_COMPARATOR_LEAN` once into a cached standalone native executable per
    `(lean_toolchain, script_sha256)`, cutting comparator execution from ~21s (`lean --run`) to ~2s.

    Stored under `~/.cache/paper2lean/comparator/` (mounted read-only under Linux `bwrap` `--ro-bind / /`).
    Returns `None` (falling back cleanly to `lean --run`) if building is unavailable or mocked.
    """
    if subprocess.run is not _ORIG_SUBPROCESS_RUN_VERIFIER:
        return None
    if not is_official_lean_toolchain(config.lean_toolchain):
        return None

    key = hashlib.sha256(
        f"{config.lean_toolchain}\n{_STATIC_NATIVE_COMPARATOR_LEAN}".encode("utf-8")
    ).hexdigest()[:16]
    exe_ext = ".exe" if os.name == "nt" else ""

    try:
        cache_root = Path.home() / ".cache" / "paper2lean" / "comparator"
        forbidden_res = forbidden_root.resolve()
    except OSError:
        return None

    with _COMPARATOR_BUILD_LOCK:
        cached = _COMPARATOR_BIN_CACHE.get(key)
        if cached is not None and cached.is_file():
            try:
                c_res = cached.resolve()
                if c_res != forbidden_res and not c_res.is_relative_to(forbidden_res):
                    return cached
            except OSError:
                pass

        try:
            cache_root.mkdir(parents=True, exist_ok=True)
            cache_res = cache_root.resolve()
        except OSError:
            return None
        if cache_res == forbidden_res or cache_res.is_relative_to(forbidden_res):
            return None
        if is_symlink_or_junction(cache_root):
            return None

        final_exe = cache_root / f"p2l_cmp_{key}{exe_ext}"
        if final_exe.is_file() and not is_symlink_or_junction(final_exe):
            _COMPARATOR_BIN_CACHE[key] = final_exe
            return final_exe

        tmp_build_dir = Path(tempfile.mkdtemp(prefix=f".p2l_cmp_build_{key}_", dir=cache_root))
        try:
            (tmp_build_dir / "lean-toolchain").write_text(
                f"{config.lean_toolchain.strip()}\n", encoding="utf-8"
            )
            (tmp_build_dir / "lakefile.toml").write_text(
                'name = "p2l_cmp"\n'
                "[[lean_exe]]\n"
                'name = "p2l_cmp"\n'
                'root = "Main"\n'
                "supportInterpreter = true\n",
                encoding="utf-8",
            )
            (tmp_build_dir / "Main.lean").write_text(
                _STATIC_NATIVE_COMPARATOR_LEAN, encoding="utf-8"
            )
            try:
                build_cmd = _lake_cmd(config, "build", "p2l_cmp", forbidden_root=forbidden_root)
            except (FileNotFoundError, ValueError):
                return None
            rc, _out, _err = _run_subprocess(build_cmd, tmp_build_dir, timeout=180)
            built_exe = tmp_build_dir / ".lake" / "build" / "bin" / f"p2l_cmp{exe_ext}"
            if rc != 0 or not built_exe.is_file() or is_symlink_or_junction(built_exe):
                return None
            try:
                os.replace(built_exe, final_exe)
            except OSError:
                if not (final_exe.is_file() and not is_symlink_or_junction(final_exe)):
                    return None
            _COMPARATOR_BIN_CACHE[key] = final_exe
            return final_exe
        except OSError:
            return None
        finally:
            try:
                if sys.version_info >= (3, 12):
                    shutil.rmtree(tmp_build_dir, onexc=_force_remove_readonly)
                else:
                    shutil.rmtree(tmp_build_dir, onerror=_force_remove_readonly)
            except OSError:
                pass


def _resolve_binary_on_explicit_path(
    exe_name: str,
    forbidden_root: Path | None = None,
    extra_search_dirs: tuple[Path, ...] = (),
) -> Path | None:
    """Resolve `exe_name` strictly from `extra_search_dirs` (e.g. toolchain sysroot bin) + explicit
    absolute `PATH` directories (never Windows CWD or workspace).

    Returns the un-dereferenced candidate path so multicall proxy symlinks (like `~/.elan/bin/leanchecker`)
    preserve `argv[0]` dispatch, while still verifying its resolved target lies outside `forbidden_root`.
    """
    raw_path = os.environ.get("PATH", "")
    if os.name == "nt":
        pathext = [
            ext.lower() for ext in os.environ.get("PATHEXT", ".EXE;.CMD;.BAT").split(";") if ext
        ]
        if any(exe_name.lower().endswith(e) for e in pathext):
            candidates = [exe_name]
        else:
            candidates = [exe_name + e for e in pathext]
    else:
        candidates = [exe_name]
    forbidden_res = forbidden_root.resolve() if forbidden_root is not None else None

    search_dirs: list[Path] = [d for d in extra_search_dirs if d is not None]
    for entry in raw_path.split(os.pathsep):
        entry = entry.strip().strip('"')
        if not entry or entry == ".":
            continue
        search_dirs.append(Path(entry))

    for dir_p in search_dirs:
        if not dir_p.is_absolute() or not dir_p.is_dir():
            continue
        try:
            dir_res = dir_p.resolve()
        except OSError:
            continue
        if forbidden_res is not None and (
            dir_res == forbidden_res or dir_res.is_relative_to(forbidden_res)
        ):
            continue
        for cname in candidates:
            cand = dir_p / cname
            if cand.is_file() and os.access(cand, os.X_OK):
                try:
                    cand_res = cand.resolve()
                except OSError:
                    continue
                if forbidden_res is None or (
                    cand_res != forbidden_res and not cand_res.is_relative_to(forbidden_res)
                ):
                    return cand
    return None


def _is_safe_workspace_rel_file(proj_resolved: Path, rel_str: str) -> bool:
    """Verify `rel_str` is a regular file inside `proj_resolved` with zero symlink/junction ancestors."""
    rel_p = Path(rel_str)
    if (
        not rel_p.parts
        or rel_str.startswith(("/", "\\"))
        or rel_p.is_absolute()
        or bool(rel_p.drive)
        or ":" in rel_str
        or ".." in rel_p.parts
    ):
        return False
    cur = proj_resolved
    for part in rel_p.parts:
        nxt = cur / part
        if is_reparse_or_escape(nxt, cur):
            return False
        cur = nxt
    try:
        cur_res = cur.resolve()
    except OSError:
        return False
    return cur_res.is_relative_to(proj_resolved) and cur.is_file()


def _parse_last_json_object(stdout: str) -> dict:
    """Parse the last outermost JSON object embedded in stdout (handles leading logs & nested dicts)."""
    text = stdout.strip()
    if not text:
        return {}
    try:
        parsed = json.loads(text)
        return parsed if isinstance(parsed, dict) else {}
    except json.JSONDecodeError:
        pass

    decoder = json.JSONDecoder()
    best_obj: dict = {}
    best_end = -1
    best_start = len(text) + 1
    for idx, ch in enumerate(text):
        if ch != "{":
            continue
        try:
            obj, end_pos = decoder.raw_decode(text, idx)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            # Prefer object reaching furthest right; break ties by smallest start (outermost dict!)
            if end_pos > best_end or (end_pos == best_end and idx < best_start):
                best_obj = obj
                best_end = end_pos
                best_start = idx
    return best_obj


_ALLOWED_LAKEFILE_TOP_KEYS: frozenset[str] = frozenset(
    {"name", "version", "defaultTargets", "leanOptions", "lean_lib", "require"}
)
_SAFE_LAKE_TOKEN_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_.-]*$")
_RESERVED_LOCAL_LIB_ROOTS_LOWER: frozenset[str] = frozenset(
    {"specs", "proofs", "mathlib", "lean", "lake", "leanchecker", "init", "std", "batteries"}
)


def _is_safe_lake_token(val: object) -> bool:
    """Reject empty, leading-dash, `.`/`..`, and embedded `..` tokens in Lake names/revs."""
    return (
        isinstance(val, str)
        and bool(_SAFE_LAKE_TOKEN_RE.fullmatch(val))
        and ".." not in val
        and val not in {".", ".."}
    )


def _validate_dep_lib_ident(raw_val: object, allow_glob_suffix: bool = False) -> str | None:
    """Return an error reason if a local dep `[[lean_lib]]` name/root/glob is non-string,
    guillemet-escaped, malformed, or collides with reserved workspace/system/stdlib roots."""
    if not isinstance(raw_val, str) or not raw_val.strip():
        return f"must be a non-empty string, got {raw_val!r}"
    if "«" in raw_val or "»" in raw_val or any(ch.isspace() for ch in raw_val):
        return f"guillemet-escaped or whitespace identifier `{raw_val}` rejected"
    core = raw_val
    if allow_glob_suffix:
        if core.endswith(".*") or core.endswith(".+"):
            core = core[:-2]
    if not is_valid_lean_ident(core):
        return f"invalid Lean module identifier `{raw_val}`"
    top_low = core.split(".")[0].lower()
    if top_low in _RESERVED_LOCAL_LIB_ROOTS_LOWER:
        return f"collides with reserved root `{top_low}` (`{raw_val}`)"
    return None


def _audit_local_dep_package(
    dep_dir: Path,
    dep_name: str,
    visited: set[Path],
    project_dir: Path | None = None,
    verify_packages_git: bool = True,
    seen_names_exact: set[str] | None = None,
    seen_names_lower: dict[str, str] | None = None,
    bfs_queue: deque[tuple[Path, str]] | None = None,
) -> list[str]:
    """Validate a local `path` Lake dependency's `lakefile.toml`, `lean-toolchain`, `<dep>/.lake`,
    nested manifests/packages, and all its `.lean` source files.

    Matches Lake v4.37's `Resolve.lean` reverse-order (`reversed(reqs)`) exact-name BFS resolution,
    while fail-closed rejecting cross-package case collisions (`CASE_COLLISION_REQUIRE`).
    """
    errs: list[str] = []
    dep_resolved = dep_dir.resolve()
    if dep_resolved in visited:
        return errs
    visited.add(dep_resolved)
    claimed_exact = seen_names_exact if seen_names_exact is not None else set()
    claimed_lower = seen_names_lower if seen_names_lower is not None else {}

    if project_dir is not None:
        proj_resolved = project_dir.resolve()
        if dep_resolved == proj_resolved or dep_resolved.is_relative_to(proj_resolved):
            return [
                f"UNSAFE_REQUIRE_PATH: dependency `{dep_name}` resolves inside workspace or `.lake/`."
            ]

    if not dep_resolved.is_dir():
        return [f"MISSING_REQUIRE_DIR: local dependency `{dep_name}` does not exist at `{dep_dir}`."]
    if (dep_resolved / "lakefile.lean").exists() or is_symlink_or_junction(dep_resolved / "lakefile.lean"):
        return [
            f"ROGUE_REQUIRE_LAKEFILE_LEAN: local dependency `{dep_name}` contains executable `lakefile.lean`."
        ]

    dep_tc_err = verify_workspace_toolchain_file(dep_resolved)
    if dep_tc_err:
        errs.append(f"DEP_TOOLCHAIN({dep_name}): {dep_tc_err}")

    # Reject symlinks/junctions under `<dep>/.lake/` (for `<dep>/.lake/packages/`, delegate to
    # `_verify_lake_packages_on_disk` so authenticated upstream doc symlinks like
    # `batteries/docs/README.md` work identically on Linux/macOS and Windows).
    dep_lake = dep_resolved / ".lake"
    if is_reparse_or_escape(dep_lake, dep_resolved):
        return [f"FORBIDDEN_SYMLINK: local dependency `{dep_name}` `.lake` must not be a symlink/junction."]
    if dep_lake.exists():
        for lake_err in _check_lake_dir_safe(dep_resolved):
            errs.append(f"DEP_LAKE({dep_name}): {lake_err}")
        try:
            for sub in sorted(dep_lake.iterdir(), key=lambda p: p.name):
                if is_reparse_or_escape(sub, dep_lake):
                    errs.append(
                        f"FORBIDDEN_SYMLINK: local dependency `{dep_name}` `.lake/{sub.name}` must not be a symlink/junction."
                    )
                elif sub.is_dir() and sub.name.lower() != "packages":
                    errs.extend(_scan_dir_for_reparse_points(sub, f"dep:{dep_name}/.lake/{sub.name}"))
        except OSError as exc:
            errs.append(f"DEP_LAKE_READ_ERROR({dep_name}): {exc}")

    dep_lf = dep_resolved / "lakefile.toml"
    if is_reparse_or_escape(dep_lf, dep_resolved) or not dep_lf.is_file():
        return [
            f"MISSING_REQUIRE_LAKEFILE_TOML: local dependency `{dep_name}` must contain a regular `lakefile.toml`."
        ]
    try:
        dep_raw = tomllib.loads(dep_lf.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return [f"MALFORMED_REQUIRE_LAKEFILE: `{dep_name}` lakefile.toml invalid: {exc}"]
    if not isinstance(dep_raw, dict):
        return [f"MALFORMED_REQUIRE_LAKEFILE: `{dep_name}` lakefile.toml root must be a table."]

    unknown_top = sorted(set(dep_raw.keys()) - _ALLOWED_LAKEFILE_TOP_KEYS)
    if unknown_top:
        errs.append(f"DISALLOWED_REQUIRE_LAKEFILE_KEYS: `{dep_name}` has unexpected keys {unknown_top}")

    dep_targets = dep_raw.get("defaultTargets")
    if dep_targets is not None:
        if not isinstance(dep_targets, list):
            errs.append(f"INVALID_REQUIRE_TARGETS: `{dep_name}` `defaultTargets` must be a list.")
        else:
            for t in dep_targets:
                bad_t = _validate_dep_lib_ident(t, allow_glob_suffix=False)
                if bad_t:
                    errs.append(f"DISALLOWED_REQUIRE_TARGET: `{dep_name}` target `{t!r}`: {bad_t}.")

    dep_opts = dep_raw.get("leanOptions")
    if dep_opts is not None:
        if not isinstance(dep_opts, dict):
            errs.append(
                f"INVALID_REQUIRE_LEAN_OPTIONS: `{dep_name}` `leanOptions` must be a TOML table (arrays rejected)."
            )
        else:
            for ok, ov in dep_opts.items():
                if not isinstance(ov, (bool, int, str)):
                    errs.append(
                        f"DISALLOWED_REQUIRE_OPTION: `{dep_name}` `leanOptions.{ok}` must be a scalar."
                    )
                elif (
                    "«" in ok
                    or "»" in ok
                    or (ok not in _ALLOWED_SET_OPTION_NAMES and not ok.startswith(_ALLOWED_SET_OPTION_PREFIXES))
                ):
                    errs.append(f"DISALLOWED_REQUIRE_OPTION: `{dep_name}` sets disallowed `leanOptions.{ok}`.")
                elif ok in {"autoImplicit", "relaxedAutoImplicit"} and ov is not False:
                    errs.append(
                        f"UNSAFE_REQUIRE_OPTION: `{dep_name}` must not enable `leanOptions.{ok} = {ov!r}`."
                    )

    dep_libs = dep_raw.get("lean_lib")
    if dep_libs is not None:
        if not isinstance(dep_libs, list):
            errs.append(f"INVALID_REQUIRE_LIB: `{dep_name}` `lean_lib` must be a list of tables.")
        else:
            for lib in dep_libs:
                if not isinstance(lib, dict):
                    errs.append(f"INVALID_REQUIRE_LIB: `{dep_name}` has non-table `[[lean_lib]]`.")
                    continue
                bad_lib_keys = sorted(set(lib.keys()) - {"name", "roots", "globs"})
                if bad_lib_keys:
                    errs.append(
                        f"DISALLOWED_REQUIRE_LIB_KEYS: `{dep_name}` `[[lean_lib]]` specifies {bad_lib_keys}."
                    )
                lname = lib.get("name")
                bad_lname = _validate_dep_lib_ident(lname, allow_glob_suffix=False)
                if bad_lname:
                    errs.append(
                        f"DISALLOWED_REQUIRE_LIB_NAME: `{dep_name}` library `{lname!r}`: {bad_lname}."
                    )
                roots = lib.get("roots")
                if roots is not None:
                    if not isinstance(roots, list):
                        errs.append(
                            f"INVALID_REQUIRE_LIB_ROOTS: `{dep_name}` `roots` must be a list of strings."
                        )
                    else:
                        for r in roots:
                            bad_r = _validate_dep_lib_ident(r, allow_glob_suffix=False)
                            if bad_r:
                                errs.append(
                                    f"DISALLOWED_REQUIRE_LIB_ROOT: `{dep_name}` root `{r!r}`: {bad_r}."
                                )
                globs = lib.get("globs")
                if globs is not None:
                    # Lake's `DecodeToml (Array Glob)` accepts both array and singleton string; validate both!
                    if isinstance(globs, str):
                        glob_items: list[object] = [globs]
                    elif isinstance(globs, list):
                        glob_items = globs
                    else:
                        errs.append(
                            f"INVALID_REQUIRE_LIB_GLOBS: `{dep_name}` `globs` must be a string or list of strings."
                        )
                        glob_items = []
                    for g in glob_items:
                        bad_g = _validate_dep_lib_ident(g, allow_glob_suffix=True)
                        if bad_g:
                            errs.append(
                                f"DISALLOWED_REQUIRE_LIB_GLOB: `{dep_name}` glob `{g!r}`: {bad_g}."
                            )

    dep_reqs = dep_raw.get("require")
    if dep_reqs is not None:
        if not isinstance(dep_reqs, list):
            errs.append(f"INVALID_REQUIRE_NESTED: `{dep_name}` `require` must be a list.")
        else:
            local_req_names_lower: set[str] = set()
            for sub_req in reversed(dep_reqs):
                if not isinstance(sub_req, dict):
                    errs.append(f"INVALID_REQUIRE_NESTED: `{dep_name}` contains non-table require.")
                    continue
                sname = sub_req.get("name")
                if not _is_safe_lake_token(sname):
                    errs.append(f"DISALLOWED_REQUIRE_NESTED: `{dep_name}` specifies unsafe require `{sname!r}`.")
                    continue
                sname_str = str(sname)
                sname_low = sname_str.lower()
                if sname_low in local_req_names_lower:
                    errs.append(
                        f"DUPLICATE_REQUIRE_NESTED: `{dep_name}` declares duplicate require `{sname_str}` (case-insensitive)."
                    )
                    continue
                local_req_names_lower.add(sname_low)
                skeys = set(sub_req.keys())
                if sname_str == "mathlib":
                    if (
                        skeys != {"name", "scope", "rev"}
                        or sub_req.get("scope") != "leanprover-community"
                        or not _is_safe_lake_token(sub_req.get("rev"))
                    ):
                        errs.append(f"UNTRUSTED_REQUIRE_NESTED: `{dep_name}` has unsafe mathlib require.")
                elif (
                    sname_low not in _RESERVED_LOCAL_LIB_ROOTS_LOWER
                    and skeys == {"name", "path"}
                    and isinstance(sub_req.get("path"), str)
                    and sub_req["path"].strip()
                ):
                    if sname_str in claimed_exact:
                        # Exact-name override by a shallower/earlier reverse-BFS `[[require]]` (matches Lake)
                        continue
                    if sname_low in claimed_lower:
                        errs.append(
                            f"CASE_COLLISION_REQUIRE: `{dep_name}` require `{sname_str}` collides case-insensitively with `{claimed_lower[sname_low]}`."
                        )
                        continue
                    sp = Path(sub_req["path"])
                    sub_dir = (dep_resolved / sp) if not sp.is_absolute() else sp
                    if is_symlink_or_junction(sub_dir):
                        errs.append(f"FORBIDDEN_SYMLINK: `{dep_name}` nested require `{sname_str}` is a symlink.")
                    else:
                        claimed_exact.add(sname_str)
                        claimed_lower[sname_low] = sname_str
                        if bfs_queue is not None:
                            bfs_queue.append((sub_dir, f"{dep_name}/{sname_str}"))
                        else:
                            errs.extend(
                                _audit_local_dep_package(
                                    sub_dir,
                                    f"{dep_name}/{sname_str}",
                                    visited,
                                    project_dir,
                                    verify_packages_git=verify_packages_git,
                                    seen_names_exact=claimed_exact,
                                    seen_names_lower=claimed_lower,
                                )
                            )
                else:
                    errs.append(f"DISALLOWED_REQUIRE_NESTED: `{dep_name}` specifies disallowed require `{sname!r}`.")

    # Validate nested `<dep>/lake-manifest.json` & `<dep>/.lake/packages/` if present
    dep_manifest = dep_resolved / "lake-manifest.json"
    dep_mf_errs: list[str] = []
    if dep_manifest.exists() or is_symlink_or_junction(dep_manifest):
        dep_mf_errs = _validate_lake_manifest_json(dep_resolved)
        for mf_err in dep_mf_errs:
            errs.append(f"DEP_MANIFEST({dep_name}): {mf_err}")
    if not dep_mf_errs:
        for pkg_err in _verify_lake_packages_on_disk(
            dep_resolved, verify_git_checkout=verify_packages_git
        ):
            errs.append(f"DEP_PACKAGES({dep_name}): {pkg_err}")

    # Audit every `.lean` source file in the local dependency (excluding `.lake/`) and reject symlinks
    for dirpath_str, dirnames, filenames in os.walk(dep_resolved, followlinks=False):
        dirpath = Path(dirpath_str)
        if dirpath == dep_resolved:
            dirnames[:] = [d for d in sorted(dirnames) if d != ".lake"]
        else:
            dirnames.sort()
        kept_dirs: list[str] = []
        for d in dirnames:
            dp = dirpath / d
            if is_reparse_or_escape(dp, dirpath):
                errs.append(
                    f"FORBIDDEN_SYMLINK: local dependency `{dep_name}` contains symlink dir `{dp.relative_to(dep_resolved)}`."
                )
            else:
                kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            fp = dirpath / fname
            rel = fp.relative_to(dep_resolved)
            if is_symlink_or_junction(fp):
                errs.append(f"FORBIDDEN_SYMLINK: local dependency `{dep_name}` contains symlink `{rel}`.")
                continue
            if not fname.lower().endswith(".lean") or not fp.is_file():
                continue
            try:
                raw_src = fp.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                errs.append(f"REQUIRE_READ_ERROR: `{dep_name}/{rel}`: {exc}")
                continue
            errs.extend(
                audit_lean_source_text(
                    raw_src,
                    f"dep:{dep_name}/{rel.as_posix()}",
                    exempt_codes={"FORBIDDEN_INSTANCE"},
                )
            )
    return errs


def _validate_lakefile_toml(
    project_dir: Path,
    verify_packages_git: bool = True,
) -> list[str]:
    """Fail-closed positive schema allowlist for `lakefile.toml` (prevents `srcDir` redirection
    into `.lake/`, rogue `moreLeanArgs`/`extern_lib`/`script`, and `.lake/`-hidden `[[require]]`)."""
    errs: list[str] = []
    lf = project_dir / "lakefile.toml"
    if is_reparse_or_escape(lf, project_dir) or not lf.is_file():
        return ["MISSING_OR_UNSAFE_LAKEFILE: `lakefile.toml` must be a regular non-symlink file."]
    try:
        raw = tomllib.loads(lf.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        return [f"MALFORMED_LAKEFILE_TOML: {exc}"]
    if not isinstance(raw, dict):
        return ["MALFORMED_LAKEFILE_TOML: root must be a table."]

    unknown_top = sorted(set(raw.keys()) - _ALLOWED_LAKEFILE_TOP_KEYS)
    if unknown_top:
        errs.append(f"DISALLOWED_LAKEFILE_KEYS: unexpected top-level key(s) {unknown_top}")

    default_targets = raw.get("defaultTargets")
    if default_targets is not None:
        if not isinstance(default_targets, list) or not all(
            isinstance(t, str) and t in {"Proofs", "Specs"} for t in default_targets
        ):
            errs.append(f"INVALID_LAKEFILE_TARGETS: disallowed `defaultTargets`: {default_targets!r}")

    lean_opts = raw.get("leanOptions")
    if not isinstance(lean_opts, dict):
        errs.append("MISSING_LAKEFILE_LEAN_OPTIONS: `leanOptions` table is required.")
    else:
        if lean_opts.get("autoImplicit") is not False or lean_opts.get("relaxedAutoImplicit") is not False:
            errs.append(
                "UNSAFE_LAKEFILE_LEAN_OPTIONS: `autoImplicit = false` and `relaxedAutoImplicit = false` are required."
            )
        for ok, ov in lean_opts.items():
            if not isinstance(ov, (bool, int, str)):
                errs.append(f"DISALLOWED_LAKEFILE_OPTION: `leanOptions.{ok}` must be a scalar.")
            elif (
                "«" in ok
                or "»" in ok
                or (ok not in _ALLOWED_SET_OPTION_NAMES and not ok.startswith(_ALLOWED_SET_OPTION_PREFIXES))
            ):
                errs.append(f"DISALLOWED_LAKEFILE_OPTION: `leanOptions.{ok}` is not permitted.")

    libs = raw.get("lean_lib")
    if not isinstance(libs, list):
        errs.append("MISSING_LAKEFILE_LIBS: `[[lean_lib]]` entries for `Specs` and `Proofs` are required.")
    else:
        lib_names: set[str] = set()
        for lib in libs:
            if not isinstance(lib, dict):
                errs.append("INVALID_LAKEFILE_LIB: each `[[lean_lib]]` entry must be a table.")
                continue
            extra_lib_keys = sorted(set(lib.keys()) - {"name"})
            if extra_lib_keys:
                errs.append(
                    f"DISALLOWED_LAKEFILE_LIB_KEYS: `[[lean_lib]]` cannot specify {extra_lib_keys} "
                    "(srcDir/roots/globs/moreLeanArgs/precompileModules are forbidden)."
                )
            lname = lib.get("name")
            if not isinstance(lname, str) or lname not in {"Specs", "Proofs"}:
                errs.append(f"DISALLOWED_LAKEFILE_LIB: unexpected lean_lib `{lname!r}`.")
            else:
                lib_names.add(lname)
        if lib_names != {"Specs", "Proofs"}:
            errs.append(f"INCOMPLETE_LAKEFILE_LIBS: expected `Specs` and `Proofs`, got {sorted(lib_names)}.")

    reqs = raw.get("require")
    if reqs is not None:
        if not isinstance(reqs, list):
            errs.append("INVALID_LAKEFILE_REQUIRE: `require` must be an array of tables.")
        else:
            proj_resolved = project_dir.resolve()
            root_req_names_lower: set[str] = set()
            seen_names_exact: set[str] = set()
            seen_names_lower: dict[str, str] = {}
            visited_dirs: set[Path] = {proj_resolved}
            bfs_queue: deque[tuple[Path, str]] = deque()
            for req in reversed(reqs):
                if not isinstance(req, dict):
                    errs.append("INVALID_LAKEFILE_REQUIRE: each `[[require]]` entry must be a table.")
                    continue
                rname = req.get("name")
                if not _is_safe_lake_token(rname):
                    errs.append(f"INVALID_LAKEFILE_REQUIRE_NAME: {rname!r}")
                    continue
                rname_str = str(rname)
                rname_low = rname_str.lower()
                if rname_low in root_req_names_lower:
                    errs.append(
                        f"DUPLICATE_LAKEFILE_REQUIRE: duplicate `[[require]]` `{rname_str}` (case-insensitive)."
                    )
                    continue
                root_req_names_lower.add(rname_low)
                rkeys = set(req.keys())
                if rname_str == "mathlib":
                    if rkeys != {"name", "scope", "rev"}:
                        errs.append(f"DISALLOWED_MATHLIB_REQUIRE_KEYS: {sorted(rkeys)}")
                    elif req.get("scope") != "leanprover-community":
                        errs.append(f"UNTRUSTED_MATHLIB_SCOPE: {req.get('scope')!r}")
                    elif not _is_safe_lake_token(req.get("rev")):
                        errs.append(f"INVALID_MATHLIB_REV: {req.get('rev')!r}")
                else:
                    if rname_low in _DISALLOWED_EXTRA_IMPORT_ROOTS_LOWER or rname_low in _RESERVED_LOCAL_LIB_ROOTS_LOWER:
                        errs.append(f"DISALLOWED_REQUIRE_NAME: `{rname_str}` is reserved.")
                    elif rkeys != {"name", "path"}:
                        errs.append(
                            f"DISALLOWED_REQUIRE_KEYS: non-mathlib require `{rname_str}` may only specify `name` and local `path`, got {sorted(rkeys)}."
                        )
                    else:
                        rpath = req.get("path")
                        if not isinstance(rpath, str) or not rpath.strip():
                            errs.append(f"INVALID_REQUIRE_PATH: empty path for `{rname_str}`.")
                            continue
                        raw_p = Path(rpath)
                        dep_path = (project_dir / raw_p) if not raw_p.is_absolute() else raw_p
                        try:
                            dep_resolved = dep_path.resolve()
                        except OSError as exc:
                            errs.append(f"UNRESOLVABLE_REQUIRE_PATH: `{rname_str}` ({exc})")
                            continue
                        if dep_resolved == proj_resolved or dep_resolved.is_relative_to(proj_resolved):
                            errs.append(
                                f"UNSAFE_REQUIRE_PATH: require `{rname_str}` path `{rpath}` must not point inside workspace or `.lake/`."
                            )
                        elif is_symlink_or_junction(dep_path):
                            errs.append(f"FORBIDDEN_SYMLINK: require `{rname_str}` path must not be a symlink/junction.")
                        elif (dep_resolved / "lakefile.lean").exists() or is_symlink_or_junction(
                            dep_resolved / "lakefile.lean"
                        ):
                            errs.append(
                                f"ROGUE_REQUIRE_LAKEFILE_LEAN: local dependency `{rname_str}` contains executable `lakefile.lean`."
                            )
                        else:
                            seen_names_exact.add(rname_str)
                            seen_names_lower[rname_low] = rname_str
                            bfs_queue.append((dep_resolved, rname_str))
            # Audit local `path` dependency graph in reverse-BFS order matching Lake v4.37 `Resolve.lean`
            while bfs_queue:
                cur_dep_dir, cur_dep_name = bfs_queue.popleft()
                errs.extend(
                    _audit_local_dep_package(
                        cur_dep_dir,
                        cur_dep_name,
                        visited_dirs,
                        project_dir,
                        verify_packages_git=verify_packages_git,
                        seen_names_exact=seen_names_exact,
                        seen_names_lower=seen_names_lower,
                        bfs_queue=bfs_queue,
                    )
                )
    return errs


_GIT_MANIFEST_URL_RE = re.compile(
    r"^https://github\.com/(?:leanprover-community|leanprover)/[A-Za-z0-9_][A-Za-z0-9_.-]*(?:\.git)?$"
)
_MATHLIB_GIT_URL_RE = re.compile(
    r"^https://github\.com/leanprover-community/mathlib4(?:\.git)?$"
)
_GIT_REV_SHA_RE = re.compile(r"^[0-9a-fA-F]{40}$")


def _validate_lake_manifest_json(project_dir: Path) -> list[str]:
    """Fail-closed validation of `lake-manifest.json` against `lakefile.toml` (prevents redirecting
    a clean package or `mathlib` to `.lake/packages/evil/lakefile.lean` or an attacker git URL)."""
    errs: list[str] = []
    mp = project_dir / "lake-manifest.json"
    if is_reparse_or_escape(mp, project_dir) or not mp.is_file():
        return ["MISSING_OR_UNSAFE_LAKE_MANIFEST: `lake-manifest.json` must be a regular non-symlink file."]
    try:
        raw = json.loads(mp.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return [f"MALFORMED_LAKE_MANIFEST: {exc}"]
    if not isinstance(raw, dict):
        return ["MALFORMED_LAKE_MANIFEST: root must be a JSON object."]

    lake_dir = raw.get("lakeDir")
    if lake_dir != ".lake":
        errs.append(f"DISALLOWED_MANIFEST_LAKE_DIR: expected `.lake`, got {lake_dir!r}.")
    pkgs_dir = raw.get("packagesDir")
    if pkgs_dir != ".lake/packages":
        errs.append(f"DISALLOWED_MANIFEST_PACKAGES_DIR: expected `.lake/packages`, got {pkgs_dir!r}.")
    pkgs = raw.get("packages")
    if not isinstance(pkgs, list):
        return [*errs, "MALFORMED_LAKE_MANIFEST: `packages` must be a JSON array."]

    # Cross-check manifest entries against `lakefile.toml`'s audited `[[require]]` declarations
    lf = project_dir / "lakefile.toml"
    has_mathlib = False
    has_any_require = False
    direct_require_names: list[str] = []
    if lf.is_file() and not is_reparse_or_escape(lf, project_dir):
        try:
            lf_raw = tomllib.loads(lf.read_text(encoding="utf-8"))
            reqs = lf_raw.get("require") if isinstance(lf_raw, dict) else None
            if isinstance(reqs, list) and reqs:
                has_any_require = True
                for r in reqs:
                    if isinstance(r, dict) and _is_safe_lake_token(r.get("name")):
                        rname = str(r["name"])
                        direct_require_names.append(rname)
                        if rname == "mathlib":
                            has_mathlib = True
        except (OSError, tomllib.TOMLDecodeError):
            errs.append("MALFORMED_LAKEFILE_TOML: cannot cross-check `lake-manifest.json`.")
            return errs

    if not has_any_require:
        if pkgs:
            errs.append(
                f"UNEXPECTED_MANIFEST_PACKAGES: `lakefile.toml` has no `[[require]]` but "
                f"`lake-manifest.json` declares {len(pkgs)} package(s)."
            )
        return errs

    proj_resolved = project_dir.resolve()
    audited_local_by_name = _collect_local_require_dep_map(project_dir)
    direct_has_mathlib = has_mathlib
    if not has_mathlib and any(
        _lakefile_declares_official_mathlib(dep_dir) for dep_dir in audited_local_by_name.values()
    ):
        has_mathlib = True
    seen_names: set[str] = set()
    seen_names_lower: set[str] = set()

    for idx, entry in enumerate(pkgs):
        if not isinstance(entry, dict):
            errs.append(f"MALFORMED_MANIFEST_PACKAGE: entry #{idx} is not an object.")
            continue
        ptype = entry.get("type")
        pname = entry.get("name")
        if not _is_safe_lake_token(pname):
            errs.append(f"INVALID_MANIFEST_PACKAGE_NAME: entry #{idx} has unsafe name {pname!r}.")
            continue
        pname_str = str(pname)
        pname_low = pname_str.lower()
        if pname_low in seen_names_lower:
            errs.append(f"DUPLICATE_MANIFEST_PACKAGE: package `{pname_str}` declared multiple times (case-insensitive).")
            continue
        seen_names.add(pname_str)
        seen_names_lower.add(pname_low)
        cfg_file = entry.get("configFile")
        if not isinstance(cfg_file, str) or "/" in cfg_file or "\\" in cfg_file or ":" in cfg_file:
            errs.append(f"UNSAFE_MANIFEST_CONFIG_FILE: package `{pname_str}` has unsafe configFile {cfg_file!r}.")
            continue
        sub_dir = entry.get("subDir")
        if sub_dir is not None:
            errs.append(f"UNSAFE_MANIFEST_SUBDIR: package `{pname_str}` may not redirect via subDir {sub_dir!r}.")
            continue
        manifest_file = entry.get("manifestFile")
        if manifest_file is not None and manifest_file != "lake-manifest.json":
            errs.append(
                f"UNSAFE_MANIFEST_NESTED_FILE: package `{pname_str}` has unexpected manifestFile {manifest_file!r}."
            )
            continue

        if ptype == "path":
            if pname_str.lower() == "mathlib":
                errs.append("DISALLOWED_MANIFEST_MATHLIB_PATH: `mathlib` cannot be redirected to a local path.")
                continue
            if entry.get("copy") not in {None, False}:
                errs.append(
                    f"DISALLOWED_MANIFEST_PATH_COPY: local path package `{pname_str}` may not set `copy = {entry.get('copy')!r}`."
                )
                continue
            if cfg_file != "lakefile.toml":
                errs.append(
                    f"ROGUE_MANIFEST_PATH_CONFIG: local path package `{pname_str}` must use `lakefile.toml`, got {cfg_file!r}."
                )
                continue
            pdir = entry.get("dir")
            if not isinstance(pdir, str) or not pdir.strip():
                errs.append(f"INVALID_MANIFEST_PATH_DIR: package `{pname_str}` missing `dir`.")
                continue
            raw_p = Path(pdir)
            cand_dir = (project_dir / raw_p) if not raw_p.is_absolute() else raw_p
            if is_symlink_or_junction(cand_dir):
                errs.append(f"FORBIDDEN_SYMLINK: manifest path package `{pname_str}` points to symlink/junction.")
                continue
            try:
                cand_res = cand_dir.resolve()
            except OSError as exc:
                errs.append(f"UNRESOLVABLE_MANIFEST_PATH: package `{pname_str}` ({exc}).")
                continue
            if cand_res == proj_resolved or cand_res.is_relative_to(proj_resolved):
                errs.append(
                    f"UNSAFE_MANIFEST_PATH_DIR: package `{pname_str}` dir `{pdir}` points inside workspace/\\.lake."
                )
                continue
            expected_dir = audited_local_by_name.get(pname_str)
            if expected_dir is None or cand_res != expected_dir:
                errs.append(
                    f"UNAUDITED_MANIFEST_PATH_DIR: package `{pname_str}` dir `{pdir}` does not match declared local require."
                )
        elif ptype == "git":
            if not has_mathlib:
                errs.append(
                    f"DISALLOWED_MANIFEST_GIT_PACKAGE: git package `{pname_str}` is forbidden when `mathlib` is not required."
                )
                continue
            if pname_low == "mathlib" and pname_str != "mathlib":
                errs.append(
                    f"DISALLOWED_MANIFEST_MATHLIB_CASE: git package `{pname_str}` collides case-insensitively with `mathlib`."
                )
                continue
            if pname_low in {k.lower() for k in audited_local_by_name}:
                errs.append(
                    f"HIJACKED_LOCAL_REQUIRE_AS_GIT: local path require `{pname_str}` cannot be replaced by a git package."
                )
                continue
            if (pname_str != "mathlib" or not direct_has_mathlib) and entry.get("inherited") is not True:
                errs.append(
                    f"DISALLOWED_DIRECT_GIT_PACKAGE: git package `{pname_str}` must be inherited."
                )
                continue
            if cfg_file not in {"lakefile.toml", "lakefile.lean"}:
                errs.append(
                    f"UNSAFE_MANIFEST_GIT_CONFIG: git package `{pname_str}` has disallowed configFile {cfg_file!r}."
                )
                continue
            url = entry.get("url")
            url_re = _MATHLIB_GIT_URL_RE if pname_str == "mathlib" else _GIT_MANIFEST_URL_RE
            if not isinstance(url, str) or ".." in url or not url_re.fullmatch(url):
                errs.append(
                    f"UNTRUSTED_MANIFEST_GIT_URL: git package `{pname_str}` has disallowed url {url!r}."
                )
                continue
            rev = entry.get("rev")
            if not isinstance(rev, str) or not _GIT_REV_SHA_RE.fullmatch(rev):
                errs.append(
                    f"INVALID_MANIFEST_GIT_REV: git package `{pname_str}` must pin a 40-hex commit SHA, got {rev!r}."
                )
        else:
            errs.append(f"DISALLOWED_MANIFEST_PACKAGE_TYPE: package `{pname_str}` has unsupported type {ptype!r}.")

    for req_name in direct_require_names:
        if req_name not in seen_names:
            errs.append(
                f"MISSING_MANIFEST_REQUIRE: `lakefile.toml` requires `{req_name}` but `lake-manifest.json` omits it."
            )
    return errs


_ALLOWED_GIT_CONFIG_KEYS: dict[str, frozenset[str]] = {
    "core": frozenset(
        {
            "repositoryformatversion",
            "filemode",
            "bare",
            "logallrefupdates",
            "symlinks",
            "ignorecase",
            "autocrlf",
            "precomposeunicode",
            "eol",
            "safecrlf",
        }
    ),
    "remote": frozenset({"url", "fetch", "promisor", "partialclonefilter", "tagopt"}),
    "branch": frozenset({"remote", "merge"}),
    "extensions": frozenset({"partialclone", "objectformat"}),
    "user": frozenset({"name", "email"}),
}
_WIN_REPARSE_LINK_TAGS_VERIFIER: frozenset[int] = frozenset(
    {
        getattr(stat, "IO_REPARSE_TAG_MOUNT_POINT", 0xA0000003),
        getattr(stat, "IO_REPARSE_TAG_SYMLINK", 0xA000000C),
    }
)


_FORBIDDEN_GIT_META_PATHS: tuple[tuple[str, ...], ...] = (
    ("commondir",),
    ("gitdir",),
    ("config.worktree",),
    ("info", "attributes"),
    ("info", "grafts"),
    ("refs", "replace"),
    ("objects", "info", "alternates"),
)
_NON_LF_LINEBREAK_CHARS: frozenset[str] = frozenset(
    {"\x00", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029"}
)
_STRIP_GIT_ENV_KEYS: frozenset[str] = frozenset(
    {
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_CONFIG",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_COUNT",
        "GIT_REPLACE_REF_BASE",
        "GIT_EXTERNAL_DIFF",
        "GIT_EXEC_PATH",
        "GIT_SSH",
        "GIT_SSH_COMMAND",
        "GIT_ASKPASS",
        "GIT_PROXY_COMMAND",
        "GIT_PAGER",
    }
)
_GIT_VERIFY_ROOT_CONFIG_FILES: tuple[str, ...] = (
    "lakefile.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)


def _parse_git_tree_entries(tree_bytes: bytes) -> dict[str, tuple[str, str]] | None:
    """Parse raw binary Git tree object into `{entry_name: (mode_str, 40-hex-oid)}`, or `None` if malformed."""
    entries: dict[str, tuple[str, str]] = {}
    i = 0
    n = len(tree_bytes)
    while i < n:
        sp = tree_bytes.find(b" ", i)
        if sp == -1 or sp == i:
            return None
        nul = tree_bytes.find(b"\x00", sp + 1)
        if nul == -1 or nul == sp + 1 or nul + 21 > n:
            return None
        try:
            mode = tree_bytes[i:sp].decode("ascii")
        except UnicodeDecodeError:
            return None
        if not mode.isdigit():
            return None
        name = tree_bytes[sp + 1 : nul].decode("utf-8", errors="surrogateescape")
        if not name or "/" in name or "\\" in name or name in {".", ".."} or name in entries:
            return None
        oid = tree_bytes[nul + 1 : nul + 21].hex()
        entries[name] = (mode, oid)
        i = nul + 21
    return entries


def _collect_verified_git_tree_blobs(
    git_safe_args: list[str],
    git_env: dict[str, str],
    pkg_name: str,
    root_tree_sha: str,
    pkg_dir: Path | None = None,
    timeout: int = 60,
) -> tuple[dict[str, tuple[str, str]], dict[str, tuple[str, str]], list[str]]:
    """Recursively fetch and SHA-1-verify every Git tree object reachable from `root_tree_sha`
    via a single `git cat-file --batch` pipe.

    Returns `(root_entries, expected_blobs, errors)` where `expected_blobs` maps every tracked
    relative POSIX path to its cryptographically authenticated `(mode, 40-hex blob OID)` tuple.
    """
    popen_kwargs: dict = {
        "cwd": Path(tempfile.gettempdir()),
        "stdin": subprocess.PIPE,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "env": git_env,
    }
    if os.name != "nt":
        popen_kwargs["start_new_session"] = True
    try:
        proc = subprocess.Popen([*git_safe_args, "cat-file", "--batch"], **popen_kwargs)
    except OSError as exc:
        return {}, {}, [f"PACKAGE_OBJECT_ERROR: failed to launch `git cat-file --batch` on `{pkg_name}`: {exc}"]

    root_entries: dict[str, tuple[str, str]] = {}
    expected_blobs: dict[str, tuple[str, str]] = {}
    errs: list[str] = []
    queue: list[tuple[str, str]] = [("", root_tree_sha.lower())]
    visited_trees = 0
    max_trees = 50000
    deadline = time.monotonic() + timeout

    try:
        assert proc.stdin is not None and proc.stdout is not None
        while queue and not errs:
            if time.monotonic() > deadline:
                errs.append(f"PACKAGE_OBJECT_TIMEOUT: `git cat-file --batch` timed out on `.lake/packages/{pkg_name}`.")
                break
            batch = queue[:64]
            del queue[:64]
            visited_trees += len(batch)
            if visited_trees > max_trees:
                errs.append(f"PACKAGE_TREE_LIMIT_EXCEEDED: `.lake/packages/{pkg_name}` exceeds {max_trees} tree objects.")
                break
            payload = "".join(f"{oid}\n" for _, oid in batch).encode("ascii")
            try:
                proc.stdin.write(payload)
                proc.stdin.flush()
            except OSError as exc:
                errs.append(f"PACKAGE_OBJECT_ERROR: `git cat-file --batch` write failed on `{pkg_name}`: {exc}")
                break

            for prefix, exp_oid in batch:
                hdr_b = proc.stdout.readline()
                if not hdr_b:
                    errs.append(
                        f"PACKAGE_OBJECT_ERROR: unexpected EOF reading tree `{exp_oid}` in `.lake/packages/{pkg_name}`."
                    )
                    break
                hdr_parts = hdr_b.decode("ascii", errors="replace").strip().split()
                if len(hdr_parts) != 3 or hdr_parts[1] != "tree" or hdr_parts[0].lower() != exp_oid:
                    errs.append(
                        f"PACKAGE_OBJECT_ERROR: invalid tree object `{exp_oid}` in `.lake/packages/{pkg_name}` (`{hdr_b.decode('ascii', errors='replace').strip()[:80]}`)."
                    )
                    break
                try:
                    obj_size = int(hdr_parts[2])
                except ValueError:
                    errs.append(f"PACKAGE_OBJECT_ERROR: invalid tree size for `{exp_oid}` in `{pkg_name}`.")
                    break
                if obj_size < 0 or obj_size > 64 * 1024 * 1024:
                    errs.append(f"PACKAGE_OBJECT_ERROR: out-of-range tree size {obj_size} in `{pkg_name}`.")
                    break
                raw_tree = proc.stdout.read(obj_size)
                trailing_nl = proc.stdout.read(1)
                if len(raw_tree) != obj_size or trailing_nl != b"\n":
                    errs.append(f"PACKAGE_OBJECT_ERROR: truncated tree `{exp_oid}` in `.lake/packages/{pkg_name}`.")
                    break
                actual_tree_sha = hashlib.sha1(
                    f"tree {obj_size}\x00".encode("ascii") + raw_tree
                ).hexdigest()
                if actual_tree_sha != exp_oid:
                    errs.append(
                        f"PACKAGE_TREE_SHA_MISMATCH: `.lake/packages/{pkg_name}` tree `{prefix or '/'}` hashes to {actual_tree_sha} != {exp_oid}."
                    )
                    break
                entries = _parse_git_tree_entries(raw_tree)
                if entries is None:
                    errs.append(
                        f"PACKAGE_TREE_MALFORMED: `.lake/packages/{pkg_name}` tree `{prefix or '/'}` is malformed."
                    )
                    break
                if prefix == "":
                    root_entries = entries
                for ename, (emode, child_oid) in entries.items():
                    rel_posix = f"{prefix}{ename}"
                    if emode == "40000":
                        queue.append((f"{rel_posix}/", child_oid))
                    elif emode in {"100644", "100755"}:
                        expected_blobs[rel_posix] = (emode, child_oid)
                    elif emode == "120000":
                        # Upstream packages (e.g. `batteries/docs/README.md`) can legitimately pin a
                        # relative documentation symlink in their authenticated commit tree; allow it
                        # ONLY for non-code/non-config paths whose on-disk target stays inside `pkg_dir`.
                        rel_l = rel_posix.lower()
                        if (
                            rel_l.endswith((".lean", ".olean", ".ilean", ".c", ".o", ".so", ".dll", ".dylib"))
                            or ename.lower() in {f.lower() for f in _GIT_VERIFY_ROOT_CONFIG_FILES}
                        ):
                            errs.append(
                                f"UNSAFE_PACKAGE_GIT_TREE_SYMLINK: `.lake/packages/{pkg_name}/{rel_posix}` code/config symlink rejected."
                            )
                            break
                        if pkg_dir is not None:
                            disk_link = pkg_dir / Path(*rel_posix.split("/"))
                            if disk_link.is_symlink():
                                try:
                                    resolved_link = disk_link.resolve()
                                    if (
                                        not resolved_link.is_relative_to(pkg_dir.resolve())
                                        or resolved_link.is_dir()
                                    ):
                                        errs.append(
                                            f"FORBIDDEN_SYMLINK: tracked symlink `.lake/packages/{pkg_name}/{rel_posix}` escapes package or points to directory."
                                        )
                                        break
                                except OSError:
                                    errs.append(
                                        f"FORBIDDEN_SYMLINK: tracked symlink `.lake/packages/{pkg_name}/{rel_posix}` unresolvable."
                                    )
                                    break
                        expected_blobs[rel_posix] = (emode, child_oid)
                    else:
                        errs.append(
                            f"UNSAFE_PACKAGE_GIT_TREE_MODE: `.lake/packages/{pkg_name}/{rel_posix}` has disallowed git mode `{emode}`."
                        )
                        break
                if errs:
                    break
        try:
            proc.stdin.close()
        except OSError:
            pass
        if not errs:
            try:
                rc = proc.wait(timeout=15)
                if rc != 0:
                    err_txt = (proc.stderr.read() if proc.stderr else b"").decode("utf-8", errors="replace").strip()
                    errs.append(
                        f"PACKAGE_OBJECT_ERROR: `git cat-file --batch` exited rc={rc} on `{pkg_name}`: {err_txt[:120]}"
                    )
            except subprocess.TimeoutExpired:
                errs.append(f"PACKAGE_OBJECT_TIMEOUT: `git cat-file --batch` failed to exit on `{pkg_name}`.")
    finally:
        if proc.poll() is None:
            if os.name == "nt":
                proc.kill()
            else:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except OSError:
                    proc.kill()
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass
    return root_entries, expected_blobs, errs


def _is_case_sensitive_git_pkg(pkg_dir: Path) -> bool:
    """True when `pkg_dir` (containing a real `.git` dir) resides on a case-sensitive filesystem.

    Uses `os.path.samefile` so a decoy `.GIT` directory on Linux cannot spoof case-insensitivity.
    """
    git_lo = pkg_dir / ".git"
    git_hi = pkg_dir / ".GIT"
    if not git_lo.is_dir():
        return os.name != "nt"
    if not git_hi.exists():
        return True
    try:
        return not os.path.samefile(git_lo, git_hi)
    except OSError:
        return True


def _audit_package_git_metadata(pkg_dir: Path, pkg_name: str, expected_url: str) -> list[str]:
    """Fail-closed positive allowlist audit of `<pkg>/.git/{config,hooks,info,refs}` BEFORE invoking `git`."""
    errs: list[str] = []
    git_dir = pkg_dir / ".git"

    # 1. Reject dangerous Git redirection/filter/replace/alternate files (file, dir, OR symlink)
    for rel_parts in _FORBIDDEN_GIT_META_PATHS:
        target = git_dir.joinpath(*rel_parts)
        if target.exists() or is_symlink_or_junction(target):
            errs.append(
                f"UNSAFE_PACKAGE_GIT_FILE: forbidden `.lake/packages/{pkg_name}/.git/{'/'.join(rel_parts)}` rejected."
            )

    # 2. Reject symlinks/junctions on core `.git` entries, packed-refs, objects/{info,pack}, and refs/**
    for core_entry in ("HEAD", "index", "refs", "objects", "info", "packed-refs"):
        ce_p = git_dir / core_entry
        if (ce_p.exists() or is_symlink_or_junction(ce_p)) and is_reparse_or_escape(ce_p, git_dir):
            errs.append(
                f"FORBIDDEN_SYMLINK: `.lake/packages/{pkg_name}/.git/{core_entry}` must not be a symlink/junction."
            )
    objs_dir = git_dir / "objects"
    if objs_dir.is_dir() and not is_reparse_or_escape(objs_dir, git_dir):
        for sub_o in ("info", "pack"):
            sp = objs_dir / sub_o
            if (sp.exists() or is_symlink_or_junction(sp)) and is_reparse_or_escape(sp, objs_dir):
                errs.append(
                    f"FORBIDDEN_SYMLINK: `.lake/packages/{pkg_name}/.git/objects/{sub_o}` must not be a symlink/junction."
                )
    refs_dir = git_dir / "refs"
    if refs_dir.is_dir() and not is_reparse_or_escape(refs_dir, git_dir):
        errs.extend(_scan_dir_for_reparse_points(refs_dir, f".lake/packages/{pkg_name}/.git/refs"))

    # Scan `.git/packed-refs` for `refs/replace/` substitutions
    packed_refs = git_dir / "packed-refs"
    if packed_refs.is_file() and not is_reparse_or_escape(packed_refs, git_dir):
        try:
            for raw_pr in packed_refs.read_text(encoding="utf-8").splitlines():
                if "refs/replace/" in raw_pr:
                    errs.append(
                        f"UNSAFE_PACKAGE_GIT_REPLACE: `.lake/packages/{pkg_name}/.git/packed-refs` contains `refs/replace/`."
                    )
                    break
        except (OSError, UnicodeDecodeError) as exc:
            errs.append(f"UNSAFE_PACKAGE_GIT_FILE: unreadable packed-refs: {exc}")
    if errs:
        return errs

    cfg_path = git_dir / "config"
    if is_reparse_or_escape(cfg_path, git_dir) or not cfg_path.is_file():
        return [f"UNSAFE_PACKAGE_GIT_CONFIG: `.lake/packages/{pkg_name}/.git/config` missing or symlink."]
    try:
        raw_cfg = cfg_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return [f"UNSAFE_PACKAGE_GIT_CONFIG: cannot read `.lake/packages/{pkg_name}/.git/config`: {exc}"]

    # Reject NUL bytes, non-LF Unicode/ASCII linebreaks, and bare CR (prevents Python/Git parser desync)
    if any(ch in raw_cfg for ch in _NON_LF_LINEBREAK_CHARS) or re.search(r"\r(?!\n)", raw_cfg):
        return [
            f"UNSAFE_PACKAGE_GIT_CONFIG: control/non-LF linebreak characters rejected in `.lake/packages/{pkg_name}/.git/config`."
        ]

    cur_sec_type = ""
    cur_sec_sub = ""
    seen_origin_url = False
    sec_re = re.compile(r'^\[\s*([A-Za-z0-9_-]+)(?:\s+"([^"]*)")?\s*\]$')
    for lineno, raw_ln in enumerate(raw_cfg.split("\n"), start=1):
        if raw_ln.endswith("\r"):
            raw_ln = raw_ln[:-1]
        if raw_ln.rstrip().endswith("\\"):
            errs.append(
                f"UNSAFE_PACKAGE_GIT_CONFIG: line continuation rejected at `.lake/packages/{pkg_name}/.git/config:{lineno}`."
            )
            continue
        ln = raw_ln.strip()
        if not ln or ln.startswith(("#", ";")):
            continue
        if ln.startswith("["):
            sm = sec_re.match(ln)
            if not sm:
                errs.append(
                    f"UNSAFE_PACKAGE_GIT_CONFIG: malformed section header at `.lake/packages/{pkg_name}/.git/config:{lineno}`."
                )
                continue
            cur_sec_type = sm.group(1).lower()
            cur_sec_sub = sm.group(2) or ""
            if cur_sec_type not in _ALLOWED_GIT_CONFIG_KEYS or (
                cur_sec_type == "remote" and cur_sec_sub != "origin"
            ):
                errs.append(
                    f"DISALLOWED_PACKAGE_GIT_SECTION: `{ln}` rejected in `.lake/packages/{pkg_name}/.git/config`."
                )
            continue
        if "=" not in ln or any(ch in ln for ch in ('"', "#", ";")):
            errs.append(
                f"UNSAFE_PACKAGE_GIT_CONFIG: disallowed syntax `{ln[:60]}` in `.lake/packages/{pkg_name}/.git/config:{lineno}`."
            )
            continue
        key, val = (p.strip() for p in ln.split("=", 1))
        key_l = key.lower()
        allowed = _ALLOWED_GIT_CONFIG_KEYS.get(cur_sec_type, frozenset())
        if key_l not in allowed:
            errs.append(
                f"DISALLOWED_PACKAGE_GIT_KEY: `{cur_sec_type}.{key}` rejected in `.lake/packages/{pkg_name}/.git/config`."
            )
            continue
        if cur_sec_type == "core" and key_l in {"bare", "symlinks"} and val.lower() not in {"false", "0"}:
            errs.append(
                f"UNSAFE_PACKAGE_GIT_CORE: `core.{key_l} = {val}` must be `false` in `.lake/packages/{pkg_name}/.git/config`."
            )
        if (
            cur_sec_type == "core"
            and key_l == "ignorecase"
            and _is_case_sensitive_git_pkg(pkg_dir)
            and val.lower() not in {"false", "0"}
        ):
            errs.append(
                f"UNSAFE_PACKAGE_GIT_CORE: `core.ignorecase = {val}` must be `false` on case-sensitive filesystems in `.lake/packages/{pkg_name}/.git/config`."
            )
        if cur_sec_type == "remote" and key_l == "url":
            if seen_origin_url:
                errs.append(
                    f"DUPLICATE_PACKAGE_REMOTE_URL: duplicate `remote.origin.url` in `.lake/packages/{pkg_name}/.git/config`."
                )
            seen_origin_url = True
            url_re = _MATHLIB_GIT_URL_RE if pkg_name.lower() == "mathlib" else _GIT_MANIFEST_URL_RE
            if ".." in val or not url_re.fullmatch(val):
                errs.append(
                    f"UNTRUSTED_PACKAGE_REMOTE_URL: `.lake/packages/{pkg_name}` remote URL `{val}` is outside trusted allowlist."
                )
            elif expected_url:
                norm_got = val.removesuffix(".git")
                norm_exp = expected_url.removesuffix(".git")
                if norm_got != norm_exp:
                    errs.append(
                        f"PACKAGE_REMOTE_URL_MISMATCH: `.lake/packages/{pkg_name}` remote URL `{val}` != `{expected_url}`."
                    )

    if not seen_origin_url:
        errs.append(
            f"PACKAGE_REMOTE_URL_MISSING: `.lake/packages/{pkg_name}/.git/config` missing required `remote.origin.url`."
        )

    # 3. Reject any non-sample files or symlinks inside `.git/hooks/`
    hooks_dir = git_dir / "hooks"
    if hooks_dir.exists() or is_symlink_or_junction(hooks_dir):
        if is_reparse_or_escape(hooks_dir, git_dir) or not hooks_dir.is_dir():
            errs.append(f"FORBIDDEN_SYMLINK: `.lake/packages/{pkg_name}/.git/hooks` must be a regular dir.")
        else:
            try:
                for hp in sorted(hooks_dir.iterdir(), key=lambda p: p.name):
                    if is_reparse_or_escape(hp, hooks_dir):
                        errs.append(
                            f"FORBIDDEN_SYMLINK: `.lake/packages/{pkg_name}/.git/hooks/{hp.name}`."
                        )
                    elif not hp.name.endswith(".sample"):
                        errs.append(
                            f"UNSAFE_PACKAGE_GIT_HOOK: active hook `.lake/packages/{pkg_name}/.git/hooks/{hp.name}` rejected."
                        )
            except OSError as exc:
                errs.append(f"UNSAFE_PACKAGE_GIT_HOOK: read error: {exc}")

    # 4. Audit `.git/info/`: reject symlinks on every child and reject ANY active rule in `exclude`
    info_dir = git_dir / "info"
    if info_dir.is_dir():
        try:
            for ip in sorted(info_dir.iterdir(), key=lambda p: p.name):
                if is_reparse_or_escape(ip, info_dir):
                    errs.append(f"FORBIDDEN_SYMLINK: `.lake/packages/{pkg_name}/.git/info/{ip.name}`.")
        except OSError as exc:
            errs.append(f"UNSAFE_PACKAGE_GIT_INFO: read error: {exc}")
        excl = info_dir / "exclude"
        if excl.is_file() and not is_reparse_or_escape(excl, info_dir):
            try:
                for raw_ln in excl.read_text(encoding="utf-8", errors="replace").splitlines():
                    if not raw_ln.strip() or raw_ln.startswith("#"):
                        continue
                    errs.append(
                        f"UNSAFE_PACKAGE_GIT_EXCLUDE: active exclude rule `{raw_ln.strip()}` rejected in `.lake/packages/{pkg_name}/.git/info/exclude`."
                    )
            except OSError as exc:
                errs.append(f"UNSAFE_PACKAGE_GIT_EXCLUDE: read error: {exc}")
    return errs


def _fast_scan_pkg_lake_dir(pkg_lake: Path, label_prefix: str) -> list[str]:
    """Fast `os.scandir()` scan of `<pkg>/.lake/` rejecting symlinks/NTFS junctions, `.lean` files,
    `config`/`cache` subdirectories, precompiled `lakefile.olean*` caches, and shadow `Specs`/`Proofs`
    artifacts inside `<pkg>/.lake/build/lib/lean/`."""
    errs: list[str] = []
    is_nt = os.name == "nt"
    win_tags = _WIN_REPARSE_LINK_TAGS_VERIFIER
    # Stack items: (dir_path, is_root, rel_prefix_lower, rel_prefix_orig)
    stack: list[tuple[str, bool, str, str]] = [(str(pkg_lake), True, "", "")]
    while stack:
        cur, is_root, rel_l, rel_orig = stack.pop()
        in_build_lib_lean = rel_l == "build/lib/lean"
        try:
            with os.scandir(cur) as it:
                for entry in it:
                    name = entry.name
                    name_l = name.lower()
                    try:
                        if entry.is_symlink():
                            rel_s = f"{rel_orig}/{name}" if rel_orig else name
                            errs.append(f"FORBIDDEN_SYMLINK: `{label_prefix}/{rel_s}` must not be a symlink.")
                            continue
                        if is_nt:
                            st = entry.stat(follow_symlinks=False)
                            if getattr(st, "st_reparse_tag", 0) in win_tags:
                                rel_s = f"{rel_orig}/{name}" if rel_orig else name
                                errs.append(f"FORBIDDEN_SYMLINK: `{label_prefix}/{rel_s}` must not be a junction.")
                                continue
                    except OSError:
                        rel_s = f"{rel_orig}/{name}" if rel_orig else name
                        errs.append(f"FORBIDDEN_SYMLINK: `{label_prefix}/{rel_s}` unreadable.")
                        continue
                    # Reject any shadow `Specs*` or `Proofs*` build artifacts under `<pkg>/.lake/build/lib/lean/`
                    if in_build_lib_lean and (
                        name_l in {"specs", "proofs"}
                        or name_l.startswith("specs.")
                        or name_l.startswith("proofs.")
                    ):
                        rel_s = f"{rel_orig}/{name}" if rel_orig else name
                        errs.append(
                            f"UNEXPECTED_PACKAGE_SHADOW_ARTIFACT: shadow artifact `{label_prefix}/{rel_s}` rejected."
                        )
                        continue
                    try:
                        is_d = entry.is_dir(follow_symlinks=False)
                    except OSError:
                        rel_s = f"{rel_orig}/{name}" if rel_orig else name
                        errs.append(f"FORBIDDEN_SYMLINK: `{label_prefix}/{rel_s}` unreadable.")
                        continue
                    if is_d:
                        if is_root and name_l in {"config", "cache"}:
                            errs.append(
                                f"UNEXPECTED_LAKE_PACKAGE_DIR: `{label_prefix}/{name}` config/cache dir rejected."
                            )
                            continue
                        next_rel_l = f"{rel_l}/{name_l}" if rel_l else name_l
                        next_rel_orig = f"{rel_orig}/{name}" if rel_orig else name
                        stack.append((entry.path, False, next_rel_l, next_rel_orig))
                    elif (
                        name_l.endswith(".lean")
                        or name_l.startswith("lakefile.olean")
                        or name_l == "package-overrides.json"
                    ):
                        rel_s = f"{rel_orig}/{name}" if rel_orig else name
                        errs.append(
                            f"UNEXPECTED_LAKE_LEAN_FILE: unexpected file `{label_prefix}/{rel_s}`."
                        )
        except OSError as exc:
            errs.append(f"LAKE_PACKAGE_READ_ERROR: `{label_prefix}`: {exc}")
    return errs


def _verify_lake_packages_on_disk(
    project_dir: Path,
    verify_git_checkout: bool = True,
    allow_unlisted_pending_update: bool = False,
) -> list[str]:
    """Verify on-disk `.lake/packages/` matches `lake-manifest.json` pinned git SHAs and is clean.

    Audits `<pkg>/.git/{config,hooks,info,refs}` with a strict positive allowlist BEFORE invoking `git`,
    verifies URL/SHA allowlists before running `git`, disables promisor/network/replace/commit-graph,
    cryptographically verifies `HEAD` commit + EVERY reachable Git subtree + root Lake config blobs
    by SHA-1, checks `ls-files -v` on the real index, verifies `ls-files --stage -z` on a fresh
    zero-stat-cache temp index matches the authenticated Merkle tree, and runs `git status`.

    Set `allow_unlisted_pending_update=True` ONLY before `lake update` when `lake-manifest.json` has
    not yet been generated (still enforces symlink, `<pkg>/.lake`, and `.git/{config,hooks,info,refs}`
    hygiene on all pre-existing package directories).
    """
    project_dir = project_dir.resolve()
    pkgs_dir = project_dir / ".lake" / "packages"
    if not pkgs_dir.exists() and not is_symlink_or_junction(pkgs_dir):
        return []
    if is_reparse_or_escape(pkgs_dir, project_dir / ".lake") or not pkgs_dir.is_dir():
        return ["FORBIDDEN_SYMLINK: `.lake/packages` must be a regular directory."]

    declared_git: dict[str, tuple[str, str]] = {}
    mp = project_dir / "lake-manifest.json"
    if mp.is_file() and not is_reparse_or_escape(mp, project_dir):
        try:
            raw = json.loads(mp.read_text(encoding="utf-8"))
            if isinstance(raw, dict) and isinstance(raw.get("packages"), list):
                for entry in raw["packages"]:
                    if (
                        isinstance(entry, dict)
                        and entry.get("type") == "git"
                        and _is_safe_lake_token(entry.get("name"))
                        and isinstance(entry.get("rev"), str)
                        and isinstance(entry.get("url"), str)
                    ):
                        pname_s = str(entry["name"])
                        rev_s = entry["rev"].strip()
                        url_s = entry["url"].strip()
                        url_re = _MATHLIB_GIT_URL_RE if pname_s == "mathlib" else _GIT_MANIFEST_URL_RE
                        if (
                            ".." not in url_s
                            and url_re.fullmatch(url_s)
                            and _GIT_REV_SHA_RE.fullmatch(rev_s)
                        ):
                            declared_git[pname_s] = (rev_s, url_s)
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            return ["MALFORMED_LAKE_MANIFEST: cannot verify on-disk `.lake/packages/`."]

    errs: list[str] = []
    try:
        entries = sorted(pkgs_dir.iterdir(), key=lambda p: p.name)
    except OSError as exc:
        return [f"LAKE_PACKAGES_READ_ERROR: {exc}"]

    if not entries:
        return []

    git_bin: Path | None = None
    git_env: dict[str, str] | None = None
    if verify_git_checkout:
        git_bin = _resolve_binary_on_explicit_path("git", forbidden_root=project_dir)
        git_env = {
            k: v
            for k, v in os.environ.items()
            if k.upper() not in _STRIP_GIT_ENV_KEYS
            and not k.upper().startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_"))
        }
        git_env["GIT_CONFIG_NOSYSTEM"] = "1"
        git_env["GIT_CONFIG_GLOBAL"] = "NUL" if os.name == "nt" else "/dev/null"
        git_env["GIT_NO_REPLACE_OBJECTS"] = "1"

    def _verify_one_entry(entry: Path) -> list[str]:
        p_errs: list[str] = []
        if is_reparse_or_escape(entry, pkgs_dir):
            return [f"FORBIDDEN_SYMLINK: `.lake/packages/{entry.name}` must not be a symlink/junction."]
        if not entry.is_dir():
            return [f"UNEXPECTED_LAKE_PACKAGE_FILE: unexpected file `.lake/packages/{entry.name}`."]
        if not allow_unlisted_pending_update and entry.name not in declared_git:
            return [
                f"UNDECLARED_LAKE_PACKAGE: directory `.lake/packages/{entry.name}` is not a valid declared git package in `lake-manifest.json`."
            ]

        expected_rev, expected_url = declared_git.get(entry.name, ("", ""))
        git_dir = entry / ".git"
        if is_reparse_or_escape(git_dir, entry) or not git_dir.is_dir():
            return [
                f"UNSAFE_PACKAGE_GIT_DIR: `.lake/packages/{entry.name}/.git` must be a real directory (not missing/symlink/gitdir pointer)."
            ]

        # Fast-mode check stops after structure + symlink check when invoked in inner probe loops
        if not verify_git_checkout:
            return p_errs

        # Reject top-level symlinks inside package & symlinks/`.lean`/config/cache/shadow artifacts inside `<pkg>/.lake`
        try:
            for child in sorted(entry.iterdir(), key=lambda p: p.name):
                if is_reparse_or_escape(child, entry):
                    p_errs.append(
                        f"FORBIDDEN_SYMLINK: `.lake/packages/{entry.name}/{child.name}` must not be a symlink/junction."
                    )
        except OSError as exc:
            p_errs.append(f"LAKE_PACKAGE_READ_ERROR: `{entry.name}`: {exc}")
            return p_errs
        pkg_lake = entry / ".lake"
        if pkg_lake.exists() and not is_reparse_or_escape(pkg_lake, entry):
            p_errs.extend(_fast_scan_pkg_lake_dir(pkg_lake, f".lake/packages/{entry.name}/.lake"))

        # Audit `.git/{config,hooks,info,refs}` with strict positive allowlist BEFORE invoking `git`
        git_meta_errs = _audit_package_git_metadata(entry, entry.name, expected_url)
        if git_meta_errs:
            p_errs.extend(git_meta_errs)
            return p_errs

        if git_bin is None or git_env is None:
            p_errs.append(
                f"PACKAGE_GIT_UNAVAILABLE: `git` not found on explicit PATH to verify `.lake/packages/{entry.name}`."
            )
            return p_errs

        git_safe_args = [
            str(git_bin),
            "--no-replace-objects",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/nonexistent",
            "-c",
            "core.pager=cat",
            "-c",
            "core.attributesFile=/nonexistent",
            "-c",
            "core.excludesFile=/nonexistent",
            "-c",
            f"core.autocrlf={'input' if os.name == 'nt' else 'false'}",
            *(("-c", "core.ignorecase=false") if _is_case_sensitive_git_pkg(entry) else ()),
            "-c",
            "core.commitGraph=false",
            "-c",
            "remote.origin.promisor=false",
            "-c",
            "protocol.allow=never",
            "-c",
            "diff.external=",
            "-c",
            "core.bare=false",
            "-C",
            str(entry.resolve()),
        ]
        rc_rev, out_rev, err_rev = _run_subprocess(
            [*git_safe_args, "rev-parse", "HEAD"],
            Path(tempfile.gettempdir()),
            timeout=30,
            env=git_env,
        )
        actual_rev = out_rev.strip().splitlines()[-1].strip() if out_rev.strip() else ""
        if expected_rev:
            if rc_rev != 0 or actual_rev.lower() != expected_rev.lower():
                p_errs.append(
                    f"PACKAGE_REV_MISMATCH: `.lake/packages/{entry.name}` HEAD ({actual_rev or err_rev.strip()[:80]}) "
                    f"does not match pinned manifest rev {expected_rev}."
                )
                return p_errs
            target_rev = expected_rev.lower()
        else:
            if rc_rev != 0 or not _GIT_REV_SHA_RE.fullmatch(actual_rev):
                p_errs.append(
                    f"PACKAGE_REV_INVALID: `.lake/packages/{entry.name}` HEAD ({actual_rev or err_rev.strip()[:80]}) is not a valid 40-hex commit SHA."
                )
                return p_errs
            target_rev = actual_rev.lower()

        rc_cm, commit_bytes, err_cm = _run_subprocess_bytes(
            [*git_safe_args, "cat-file", "commit", target_rev],
            Path(tempfile.gettempdir()),
            timeout=30,
            env=git_env,
        )
        if rc_cm != 0:
            p_errs.append(
                f"PACKAGE_OBJECT_ERROR: `git cat-file commit` failed on `.lake/packages/{entry.name}`: {err_cm.decode('utf-8', errors='replace').strip()[:120]}"
            )
            return p_errs
        commit_sha = hashlib.sha1(
            f"commit {len(commit_bytes)}\x00".encode("ascii") + commit_bytes
        ).hexdigest()
        if commit_sha != target_rev:
            p_errs.append(
                f"PACKAGE_COMMIT_SHA_MISMATCH: `.lake/packages/{entry.name}` commit object hashes to {commit_sha} != {target_rev}."
            )
            return p_errs
        tree_m = re.match(r"^tree ([0-9a-f]{40})\n", commit_bytes.decode("utf-8", errors="replace"))
        if not tree_m:
            p_errs.append(f"PACKAGE_COMMIT_MALFORMED: `.lake/packages/{entry.name}` HEAD commit missing tree header.")
            return p_errs
        root_tree_sha = tree_m.group(1)
        root_entries, expected_blobs, tree_errs = _collect_verified_git_tree_blobs(
            git_safe_args, git_env, entry.name, root_tree_sha, pkg_dir=entry
        )
        if tree_errs:
            p_errs.extend(tree_errs)
            return p_errs
        for cfg_name in _GIT_VERIFY_ROOT_CONFIG_FILES:
            if cfg_name in root_entries:
                _mode, exp_blob_sha = root_entries[cfg_name]
                disk_cfg = entry / cfg_name
                if is_reparse_or_escape(disk_cfg, entry) or not disk_cfg.is_file():
                    p_errs.append(
                        f"PACKAGE_CONFIG_BLOB_MISSING: `.lake/packages/{entry.name}/{cfg_name}` missing or symlink."
                    )
                    continue
                try:
                    disk_bytes = disk_cfg.read_bytes()
                except OSError as exc:
                    p_errs.append(f"PACKAGE_CONFIG_READ_ERROR: `.lake/packages/{entry.name}/{cfg_name}`: {exc}")
                    continue
                got_blob_sha = hashlib.sha1(
                    f"blob {len(disk_bytes)}\x00".encode("ascii") + disk_bytes
                ).hexdigest()
                if got_blob_sha != exp_blob_sha and os.name == "nt" and b"\r\n" in disk_bytes:
                    lf_bytes = disk_bytes.replace(b"\r\n", b"\n")
                    got_blob_sha = hashlib.sha1(
                        f"blob {len(lf_bytes)}\x00".encode("ascii") + lf_bytes
                    ).hexdigest()
                if got_blob_sha != exp_blob_sha:
                    p_errs.append(
                        f"PACKAGE_CONFIG_BLOB_MISMATCH: `.lake/packages/{entry.name}/{cfg_name}` SHA-1 {got_blob_sha} != tree blob {exp_blob_sha}."
                    )

        rc_ls, out_ls, err_ls = _run_subprocess(
            [*git_safe_args, "ls-files", "-v"],
            Path(tempfile.gettempdir()),
            timeout=30,
            env=git_env,
        )
        if rc_ls != 0:
            p_errs.append(
                f"PACKAGE_INDEX_READ_ERROR: `git ls-files -v` failed on `.lake/packages/{entry.name}`: {err_ls.strip()[:120]}"
            )
            return p_errs
        bad_idx_line = next((ln for ln in out_ls.splitlines() if ln and not ln.startswith("H ")), "")
        if bad_idx_line:
            p_errs.append(
                f"PACKAGE_INDEX_FLAG_TAMPERED: `.lake/packages/{entry.name}` contains non-normal index entry `{bad_idx_line[:100]}`."
            )
            return p_errs

        with tempfile.TemporaryDirectory(prefix="p2l_gitidx_") as tmp_idx_dir:
            tmp_idx_env = dict(git_env)
            tmp_idx_env["GIT_INDEX_FILE"] = str(Path(tmp_idx_dir) / "index")
            rc_rt, _out_rt, err_rt = _run_subprocess(
                [*git_safe_args, "read-tree", target_rev],
                Path(tempfile.gettempdir()),
                timeout=30,
                env=tmp_idx_env,
            )
            if rc_rt != 0:
                p_errs.append(
                    f"PACKAGE_INDEX_BUILD_ERROR: `git read-tree` failed on `.lake/packages/{entry.name}`: {err_rt.strip()[:120]}"
                )
                return p_errs
            rc_stg, out_stg_b, err_stg_b = _run_subprocess_bytes(
                [*git_safe_args, "ls-files", "--stage", "-z"],
                Path(tempfile.gettempdir()),
                timeout=30,
                env=tmp_idx_env,
            )
            if rc_stg != 0:
                p_errs.append(
                    f"PACKAGE_INDEX_STAGE_ERROR: `git ls-files --stage` failed on `.lake/packages/{entry.name}`: {err_stg_b.decode('utf-8', errors='replace').strip()[:120]}"
                )
                return p_errs
            index_blobs: dict[str, tuple[str, str]] = {}
            stage_bad = False
            for rec in out_stg_b.split(b"\x00"):
                if not rec:
                    continue
                tab = rec.find(b"\t")
                if tab == -1:
                    stage_bad = True
                    break
                meta_parts = rec[:tab].decode("ascii", errors="replace").split()
                if len(meta_parts) != 3 or meta_parts[2] != "0" or meta_parts[0] not in {"100644", "100755", "120000"}:
                    stage_bad = True
                    break
                path_s = rec[tab + 1 :].decode("utf-8", errors="surrogateescape")
                if path_s in index_blobs:
                    stage_bad = True
                    break
                index_blobs[path_s] = (meta_parts[0], meta_parts[1].lower())
            if stage_bad or index_blobs != expected_blobs:
                p_errs.append(
                    f"PACKAGE_INDEX_TREE_MISMATCH: `.lake/packages/{entry.name}` read-tree index does not match cryptographically verified Merkle tree for `{target_rev}`."
                )
                return p_errs
            rc_st, out_st, err_st = _run_subprocess(
                [*git_safe_args, "status", "--porcelain", "--untracked-files=all", "--ignored=matching"],
                Path(tempfile.gettempdir()),
                timeout=60,
                env=tmp_idx_env,
            )
        if rc_st != 0:
            p_errs.append(
                f"PACKAGE_WORKTREE_DIRTY: `git status` failed on `.lake/packages/{entry.name}`: {err_st.strip()[:120]}"
            )
            return p_errs
        for raw_st_ln in out_st.splitlines():
            if not raw_st_ln:
                continue
            if raw_st_ln.startswith("!! "):
                ign_rel = raw_st_ln[3:].strip().strip('"')
                if ign_rel == ".lake/":
                    continue
                ign_path = entry / ign_rel
                if (
                    ign_rel.endswith(".hash")
                    and not ign_rel.endswith("/")
                    and not is_symlink_or_junction(ign_path)
                    and ign_path.is_file()
                ):
                    continue
                p_errs.append(
                    f"UNEXPECTED_PACKAGE_IGNORED_FILE: `.lake/packages/{entry.name}` contains ignored path `{ign_rel}`."
                )
                break
            else:
                p_errs.append(
                    f"PACKAGE_WORKTREE_DIRTY: `.lake/packages/{entry.name}` has modified/untracked files ({raw_st_ln[:120]})."
                )
                break
        return p_errs

    if verify_git_checkout and len(entries) > 1:
        max_w = min(len(entries), max(2, os.cpu_count() or 2), 6)
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            for sub_errs in pool.map(_verify_one_entry, entries):
                errs.extend(sub_errs)
    else:
        for entry in entries:
            errs.extend(_verify_one_entry(entry))
    return errs


def _validate_workspace_lake_config(
    project_dir: Path,
    require_files: bool = False,
    verify_packages_git: bool = False,
) -> list[str]:
    """Single authoritative pre-Lake security gate used before every `lake` invocation."""
    errs: list[str] = []
    if (project_dir / "lakefile.lean").exists() or is_symlink_or_junction(project_dir / "lakefile.lean"):
        errs.append("ROGUE_LAKEFILE_LEAN: refusing Lake execution while `lakefile.lean` exists.")
    tc_err = verify_workspace_toolchain_file(project_dir)
    if tc_err:
        errs.append(tc_err)
    errs.extend(_check_lake_dir_safe(project_dir))
    lf = project_dir / "lakefile.toml"
    if require_files or lf.exists() or is_symlink_or_junction(lf):
        errs.extend(_validate_lakefile_toml(project_dir, verify_packages_git=verify_packages_git))
    mf = project_dir / "lake-manifest.json"
    mf_errs: list[str] = []
    if require_files or mf.exists() or is_symlink_or_junction(mf):
        mf_errs = _validate_lake_manifest_json(project_dir)
        errs.extend(mf_errs)
    if not mf_errs:
        errs.extend(_verify_lake_packages_on_disk(project_dir, verify_git_checkout=verify_packages_git))
    return errs


_ALLOWED_COMPARATOR_KEYS: frozenset[str] = frozenset(
    {
        "challenge_module",
        "solution_module",
        "theorem_names",
        "definition_names",
        "permitted_axioms",
    }
)


def _validate_comparator_config(comp_cfg: dict, config: PipelineConfig) -> list[str]:
    errs: list[str] = []
    unknown_keys = sorted(set(comp_cfg.keys()) - _ALLOWED_COMPARATOR_KEYS)
    if unknown_keys:
        errs.append(
            f"comparator.json contains disallowed/unexpected key(s): {unknown_keys} "
            "(external_kernels and custom comparator options are forbidden)."
        )
    if comp_cfg.get("challenge_module") != "Specs.Challenge":
        errs.append(
            f"comparator.json challenge_module must be 'Specs.Challenge', got {comp_cfg.get('challenge_module')!r}"
        )
    if comp_cfg.get("solution_module") != "Proofs.Solution":
        errs.append(
            f"comparator.json solution_module must be 'Proofs.Solution', got {comp_cfg.get('solution_module')!r}"
        )
    def_names = comp_cfg.get("definition_names", [])
    if not isinstance(def_names, list) or len(def_names) != 0:
        errs.append(
            f"comparator.json `definition_names` must be empty (0 definition holes), got {def_names!r}"
        )
    thms = comp_cfg.get("theorem_names")
    if not isinstance(thms, list) or not thms:
        errs.append("comparator.json must contain a non-empty `theorem_names` list.")
    else:
        for t in thms:
            if not isinstance(t, str) or not is_valid_lean_ident(t):
                errs.append(f"Invalid theorem identifier in comparator.json: {t!r}")
    perms = comp_cfg.get("permitted_axioms")
    if not isinstance(perms, list):
        errs.append("comparator.json must specify `permitted_axioms` list.")
    else:
        allowed_cfg = set(config.permitted_axioms)
        for a in perms:
            if not isinstance(a, str) or not is_valid_lean_ident(a):
                errs.append(f"Invalid axiom identifier in comparator.json: {a!r}")
            elif a not in allowed_cfg:
                errs.append(
                    f"comparator.json permits axiom `{a}` not allowed by PipelineConfig.permitted_axioms."
                )
    return errs


def _write_comparator_script(project_dir: Path) -> Path:
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        raise ValueError(
            f"Refusing to write comparator script into unsafe `.lake` directory: {'; '.join(lake_viols)}"
        )
    script_dir = project_dir / ".lake" / "p2l_exports"
    script_dir.mkdir(parents=True, exist_ok=True)
    script_path = script_dir / "_native_comparator.lean"
    safe_write_text(script_path, _STATIC_NATIVE_COMPARATOR_LEAN, script_dir)
    return script_path


def _snapshot_workspace_proof_digests(project_dir: Path) -> tuple[dict[str, str], list[str]]:
    """Snapshot SHA-256 digests of all non-`.lake` `.lean` files + detect any symlinks/junctions."""
    digests: dict[str, str] = {}
    links: list[str] = []
    for dirpath_str, dirnames, filenames in os.walk(project_dir, followlinks=False):
        dirpath = Path(dirpath_str)
        if dirpath == project_dir:
            dirnames[:] = [d for d in sorted(dirnames) if d != ".lake"]
        else:
            dirnames.sort()
        kept_dirs: list[str] = []
        for d in dirnames:
            dp = dirpath / d
            if is_reparse_or_escape(dp, dirpath):
                links.append(str(dp.relative_to(project_dir)))
            else:
                kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            fp = dirpath / fname
            rel = str(fp.relative_to(project_dir))
            if is_symlink_or_junction(fp):
                links.append(rel)
                continue
            if fname.lower().endswith(".lean") and fp.is_file():
                try:
                    digests[rel] = _sha256_file(fp)
                except OSError:
                    digests[rel] = "<unreadable>"
    return digests, sorted(links)


def _extract_check_axioms_string(check_json: dict) -> str:
    cur: object = check_json
    for key in ("report", "check_axioms", "output", "str", "string"):
        if not isinstance(cur, dict):
            return ""
        cur = cur.get(key)
    return cur if isinstance(cur, str) else ""


def _workspace_has_non_mathlib_external_packages(project_dir: Path) -> bool:
    """True if the workspace has any non-Mathlib `[[require]]` or unexpected `.lake/packages/` dir."""
    if _collect_local_require_dep_dirs(project_dir):
        return True
    lf = project_dir / "lakefile.toml"
    has_mathlib = False
    if lf.is_file() and not is_reparse_or_escape(lf, project_dir):
        try:
            raw = tomllib.loads(lf.read_text(encoding="utf-8"))
            reqs = raw.get("require")
            if isinstance(reqs, list):
                for req in reqs:
                    if isinstance(req, dict):
                        if req.get("name") == "mathlib":
                            has_mathlib = True
                        else:
                            return True
        except (OSError, tomllib.TOMLDecodeError):
            return True
    pkg_dir = project_dir / ".lake" / "packages"
    if pkg_dir.exists() and any(pkg_dir.iterdir()) and not has_mathlib:
        return True
    return False


def _snapshot_specs_build_artifacts(project_dir: Path) -> dict[str, str]:
    """Snapshot SHA-256 digests of compiled `Specs` build outputs under `.lake/build/lib/lean/`."""
    lib_dir = project_dir / ".lake" / "build" / "lib" / "lean"
    digests: dict[str, str] = {}
    if _has_reparse_prefix(project_dir, (".lake", "build", "lib", "lean")):
        return {"<lib_dir>": "<symlink>"}
    if not lib_dir.is_dir():
        return digests
    for dirpath_str, dirnames, filenames in os.walk(lib_dir, followlinks=False):
        dirpath = Path(dirpath_str)
        kept: list[str] = []
        for d in sorted(dirnames):
            dp = dirpath / d
            if is_reparse_or_escape(dp, dirpath):
                digests[dp.relative_to(lib_dir).as_posix()] = "<symlink>"
            else:
                kept.append(d)
        dirnames[:] = kept
        for fname in sorted(filenames):
            fp = dirpath / fname
            rel = fp.relative_to(lib_dir).as_posix()
            rel_l = rel.lower()
            if not (rel_l.startswith("specs/") or rel_l.startswith("specs.")):
                continue
            if is_symlink_or_junction(fp):
                digests[rel] = "<symlink>"
            elif fp.is_file():
                try:
                    digests[rel] = _sha256_file(fp)
                except OSError:
                    digests[rel] = "<unreadable>"
    return digests


def _snapshot_local_dep_build_artifacts(project_dir: Path) -> dict[str, dict[str, str]]:
    """Snapshot SHA-256 digests of compiled build outputs under `<dep>/.lake/build/lib/lean/` for
    every audited local `path` `[[require]]` dependency."""
    result: dict[str, dict[str, str]] = {}
    for dep_dir in _collect_local_require_dep_dirs(project_dir):
        lib_dir = dep_dir / ".lake" / "build" / "lib" / "lean"
        dep_key = dep_dir.as_posix()
        dep_digests: dict[str, str] = {}
        if _has_reparse_prefix(dep_dir, (".lake", "build", "lib", "lean")):
            dep_digests["<lib_dir>"] = "<symlink>"
        elif lib_dir.is_dir():
            for dirpath_str, dirnames, filenames in os.walk(lib_dir, followlinks=False):
                dirpath = Path(dirpath_str)
                kept: list[str] = []
                for d in sorted(dirnames):
                    dp = dirpath / d
                    if is_reparse_or_escape(dp, dirpath):
                        dep_digests[dp.relative_to(lib_dir).as_posix()] = "<symlink>"
                    else:
                        kept.append(d)
                dirnames[:] = kept
                for fname in sorted(filenames):
                    fp = dirpath / fname
                    rel = fp.relative_to(lib_dir).as_posix()
                    if is_symlink_or_junction(fp):
                        dep_digests[rel] = "<symlink>"
                    elif fp.is_file():
                        try:
                            dep_digests[rel] = _sha256_file(fp)
                        except OSError:
                            dep_digests[rel] = "<unreadable>"
        result[dep_key] = dep_digests
    return result


def _verify_sanity_module(
    project_dir: Path,
    config: PipelineConfig,
    use_bwrap: bool = False,
) -> list[str]:
    project_dir = project_dir.resolve()
    if not (project_dir / "Specs" / "Sanity.lean").exists():
        return []
    errs: list[str] = []
    checker_exe = "leanchecker-paranoid" if config.paranoid_kernels else "leanchecker"
    toolchain_bin = _resolve_toolchain_bin_dir(config, project_dir)
    extra_search = (toolchain_bin,) if toolchain_bin is not None else ()
    checker_path = _resolve_binary_on_explicit_path(
        checker_exe, project_dir, extra_search_dirs=extra_search
    )
    if checker_path is None:
        return [
            f"{checker_exe} not found in toolchain bin or explicit PATH (CWD/workspace binaries are ignored)."
        ]
    lean_path = _resolve_binary_on_explicit_path("lean", project_dir, extra_search_dirs=extra_search)
    if lean_path is None:
        return ["`lean` not found in toolchain bin or explicit PATH (CWD/workspace binaries are ignored)."]
    lc_args = ["env", str(checker_path)]
    uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
    if config.paranoid_kernels or (
        not uses_mathlib and _workspace_has_non_mathlib_external_packages(project_dir)
    ):
        lc_args.append("--fresh")
    lc_args.append("Specs.Sanity")
    try:
        lc_cmd = _maybe_sandbox_cmd(
            _lake_cmd(config, *lc_args, forbidden_root=project_dir),
            project_dir,
            use_bwrap=use_bwrap,
            ro_lake=True,
        )
        cmp_bin = _get_or_build_comparator_binary(config, project_dir)
        if cmp_bin is not None:
            san_base = _lake_cmd(
                config,
                "env",
                str(cmp_bin),
                str(project_dir / "comparator.json"),
                "--sanity-only",
                forbidden_root=project_dir,
            )
        else:
            script_path = _write_comparator_script(project_dir)
            san_base = _lake_cmd(
                config,
                "env",
                str(lean_path),
                "--run",
                str(script_path),
                str(project_dir / "comparator.json"),
                "--sanity-only",
                forbidden_root=project_dir,
            )
        san_cmd = _maybe_sandbox_cmd(san_base, project_dir, use_bwrap=use_bwrap, ro_lake=True)
    except (ValueError, FileNotFoundError) as exc:
        errs.append(str(exc))
        return errs

    # Run `leanchecker Specs.Sanity` and `--sanity-only` comparator concurrently (both read-only)
    with ThreadPoolExecutor(max_workers=2) as pool:
        f_lc = pool.submit(_run_subprocess, lc_cmd, project_dir, 300)
        f_san = pool.submit(_run_subprocess, san_cmd, project_dir, 180)
        rc, out, err = f_lc.result()
        rc2, out2, err2 = f_san.result()
    if rc != 0:
        errs.append(f"{checker_exe} failed on Specs.Sanity (rc={rc}): {(err or out).strip()[:800]}")
    if rc2 != 0 or "SANITY_OK" not in out2:
        errs.append(f"Specs.Sanity axiom check failed (rc={rc2}): {(out2 + err2).strip()[:800]}")
    return errs


def _run_native_kernel_comparator_and_check(
    project_dir: Path,
    config: PipelineConfig,
    comp_cfg: dict,
    use_bwrap: bool = False,
) -> tuple[bool, bool, list[str], list[str]]:
    project_dir = project_dir.resolve()
    errors: list[str] = []
    axioms_used: set[str] = set()
    has_sanity = (project_dir / "Specs" / "Sanity.lean").exists()

    checker_exe = "leanchecker-paranoid" if config.paranoid_kernels else "leanchecker"
    toolchain_bin = _resolve_toolchain_bin_dir(config, project_dir)
    extra_search = (toolchain_bin,) if toolchain_bin is not None else ()
    checker_path = _resolve_binary_on_explicit_path(
        checker_exe, project_dir, extra_search_dirs=extra_search
    )
    lean_path = _resolve_binary_on_explicit_path("lean", project_dir, extra_search_dirs=extra_search)
    if checker_path is None:
        errors.append(
            f"{checker_exe} not found in toolchain bin or explicit PATH (CWD/workspace binaries are ignored)."
        )
        return False, False, [], errors
    if lean_path is None:
        errors.append(
            "`lean` not found in toolchain bin or explicit PATH (CWD/workspace binaries are ignored)."
        )
        return False, False, [], errors

    has_non_mathlib_pkgs = _workspace_has_non_mathlib_external_packages(project_dir)
    check_ok = True
    targets = _discover_local_lean_modules(project_dir)
    if comp_cfg["solution_module"] not in targets:
        targets.append(comp_cfg["solution_module"])
    # Also kernel-check every COMPILED module from any local `path` `[[require]]` dependency
    for dep_dir in _collect_local_require_dep_dirs(project_dir):
        dep_olean_root = dep_dir / ".lake" / "build" / "lib" / "lean"
        if _has_reparse_prefix(dep_dir, (".lake", "build", "lib", "lean")) or not dep_olean_root.is_dir():
            continue
        for dirpath_str, dirnames, filenames in os.walk(dep_olean_root, followlinks=False):
            dirpath = Path(dirpath_str)
            dirnames.sort()
            for fname in sorted(filenames):
                if not fname.lower().endswith(".olean"):
                    continue
                p = dirpath / fname
                if is_symlink_or_junction(p) or not p.is_file():
                    continue
                mod_name = ".".join(p.relative_to(dep_olean_root).with_suffix("").parts)
                if mod_name and mod_name not in targets:
                    targets.append(mod_name)
    uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
    lc_jobs: list[tuple[str, list[str]]] = []
    for mod in targets:
        # Use `--fresh` when `paranoid_kernels=True`, or when non-Mathlib external packages exist
        # without Mathlib (note: `--fresh` on `import Mathlib` replays all 9,000+ Mathlib modules
        # and is reserved for explicit `paranoid_kernels=True`).
        use_fresh = config.paranoid_kernels or (
            not uses_mathlib
            and has_non_mathlib_pkgs
            and mod in {comp_cfg["solution_module"], "Specs.Sanity"}
        )
        lc_args = ["env", str(checker_path)]
        if use_fresh:
            lc_args.append("--fresh")
        lc_args.append(mod)
        try:
            lc_cmd = _maybe_sandbox_cmd(
                _lake_cmd(config, *lc_args, forbidden_root=project_dir),
                project_dir,
                use_bwrap=use_bwrap,
                ro_lake=True,
            )
        except (FileNotFoundError, ValueError) as exc:
            check_ok = False
            errors.append(str(exc))
            break
        lc_jobs.append((mod, lc_cmd))

    cmp_cmd: list[str] | None = None
    try:
        cmp_bin = _get_or_build_comparator_binary(config, project_dir)
        if cmp_bin is not None:
            cmp_args = ["env", str(cmp_bin), str(project_dir / "comparator.json")]
        else:
            script_path = _write_comparator_script(project_dir)
            cmp_args = [
                "env",
                str(lean_path),
                "--run",
                str(script_path),
                str(project_dir / "comparator.json"),
            ]
        if has_sanity:
            cmp_args.append("--check-sanity")
        cmp_cmd = _maybe_sandbox_cmd(
            _lake_cmd(config, *cmp_args, forbidden_root=project_dir),
            project_dir,
            use_bwrap=use_bwrap,
            ro_lake=True,
        )
    except (ValueError, FileNotFoundError) as exc:
        errors.append(str(exc))
        return False, check_ok, sorted(axioms_used), errors

    cmp_timeout = 420 if uses_mathlib else 180
    # Run all read-only `leanchecker` module checks AND the native kernel comparator concurrently!
    total_jobs = len(lc_jobs) + 1
    max_w = min(total_jobs, max(2, os.cpu_count() or 2), 4)
    with ThreadPoolExecutor(max_workers=max_w) as pool:
        lc_futs = [(mod, pool.submit(_run_subprocess, cmd, project_dir, 300)) for mod, cmd in lc_jobs]
        cmp_fut = pool.submit(_run_subprocess, cmp_cmd, project_dir, cmp_timeout)
        for mod, fut in lc_futs:
            rc, out, err = fut.result()
            if rc != 0:
                check_ok = False
                errors.append(f"{checker_exe} failed on {mod} (rc={rc}): {(err or out).strip()[:800]}")
        rc, out, err = cmp_fut.result()

    comparator_ok = rc == 0 and "COMPARATOR_OK" in out
    if not comparator_ok:
        errors.append(f"Native kernel comparator rejected (rc={rc}): {(out + err).strip()[:900]}")

    for line in out.splitlines():
        if line.startswith("AXIOMS:"):
            raw = line[len("AXIOMS:") :].strip()
            if raw:
                axioms_used.update(a.strip() for a in raw.split(",") if a.strip())

    return comparator_ok, check_ok, sorted(axioms_used), errors


def verify_lean_project(
    project_dir: Path,
    config: PipelineConfig,
    expected_digests: dict[str, str] | None = None,
) -> VerificationReport:
    """Execute the full Stage 6 hardened verification gate (pre-build -> clean build -> kernel)."""
    project_dir = project_dir.resolve()
    errors: list[str] = []
    warnings: list[str] = []

    manifest_violations = verify_specs_manifest(
        project_dir,
        expected_digests=expected_digests,
        allow_missing_manifest=False,
    )
    errors.extend(manifest_violations)

    # Validate both configured toolchain and workspace `lean-toolchain` are official Lean 4 releases
    if not is_official_lean_toolchain(config.lean_toolchain):
        errors.append(
            f"UNTRUSTED_TOOLCHAIN: refusing non-official lean_toolchain {config.lean_toolchain!r}."
        )
    tc_err = verify_workspace_toolchain_file(project_dir)
    if tc_err:
        errors.append(tc_err)

    comp_path = project_dir / "comparator.json"
    if not comp_path.exists():
        errors.append(f"Missing comparator.json in {project_dir}")
        return VerificationReport(
            accepted=False,
            sandboxed=False,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=False,
            errors=errors,
            warnings=warnings,
        )
    try:
        comp_cfg = json.loads(comp_path.read_text(encoding="utf-8"))
        if not isinstance(comp_cfg, dict):
            raise ValueError("comparator.json root must be an object")
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        errors.append(f"Malformed comparator.json: {exc}")
        return VerificationReport(
            accepted=False,
            sandboxed=False,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=False,
            errors=errors,
            warnings=warnings,
        )
    errors.extend(_validate_comparator_config(comp_cfg, config))
    errors.extend(_validate_lakefile_toml(project_dir))
    mf_errors = _validate_lake_manifest_json(project_dir)
    errors.extend(mf_errors)
    if not mf_errors:
        errors.extend(_verify_lake_packages_on_disk(project_dir))
    if (
        not config.paranoid_kernels
        and (project_dir / ".lake" / "packages").is_dir()
        and any((project_dir / ".lake" / "packages").iterdir())
    ):
        warnings.append(
            "Pre-built `.olean` caches in `.lake/packages/` are trusted without full kernel replay "
            "when `paranoid_kernels = false`; enable `paranoid_kernels = true` when verifying untrusted third-party Mathlib archives."
        )

    extra_allowed = tuple(
        dict.fromkeys(
            [
                *config.allowed_import_prefixes,
                *(
                    extract_frozen_require_import_prefixes(project_dir)
                    if not manifest_violations
                    else ()
                ),
            ]
        )
    )
    static_violations = _audit_entire_workspace(project_dir, extra_allowed_imports=extra_allowed)
    static_ok = len(static_violations) == 0 and len(manifest_violations) == 0
    errors.extend(static_violations)

    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if not has_bwrap and config.require_sandbox:
        errors.append("require_sandbox=true but Linux `bwrap` is unavailable; aborting before build.")

    if errors:
        return VerificationReport(
            accepted=False,
            sandboxed=False,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=static_ok,
            errors=errors,
            warnings=warnings,
        )

    # Pin pre-build in-memory digests (even when `expected_digests=None`, e.g. `paper2lean verify`)
    # so an unsandboxed `lake build` cannot silently rewrite both Specs/ AND `.specs_manifest.json`
    # or mutate audited `Proofs/*.lean` files before the comparator runs.
    pinned_spec_digests = (
        expected_digests if expected_digests is not None else compute_specs_digests(project_dir)
    )
    manifest_disk = project_dir / ".specs_manifest.json"
    pre_manifest_hash = (
        _sha256_file(manifest_disk)
        if manifest_disk.is_file() and not is_symlink_or_junction(manifest_disk)
        else None
    )
    pre_proof_digests, pre_links = _snapshot_workspace_proof_digests(project_dir)

    # 1. Fail-closed purge of `.lake/build` (including read-only `.olean`s on Windows)
    clean_errors = _clean_local_build_artifacts(project_dir)
    if clean_errors:
        errors.extend(clean_errors)
        return VerificationReport(
            accepted=False,
            sandboxed=False,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=static_ok,
            errors=errors,
            warnings=warnings,
        )

    # Two-phase clean build: compile frozen `Specs.*` first, pin their `.olean` artifacts in
    # memory, then compile `Proofs.Solution` and assert no `Specs.*` build artifact was altered.
    specs_targets = ["Specs.Defs", "Specs.Challenge"]
    if (project_dir / "Specs" / "Sanity.lean").exists():
        specs_targets.append("Specs.Sanity")
    (project_dir / ".lake").mkdir(exist_ok=True)
    use_bwrap = has_bwrap and config.require_sandbox
    uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
    build_timeout = 600 if uses_mathlib else 300
    try:
        specs_build_cmd = _maybe_sandbox_cmd(
            _lake_cmd(config, "build", *specs_targets, forbidden_root=project_dir),
            project_dir,
            use_bwrap=use_bwrap,
            writable_local_deps=True,
        )
    except FileNotFoundError as exc:
        errors.append(str(exc))
        return VerificationReport(
            accepted=False,
            sandboxed=use_bwrap,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=static_ok,
            errors=errors,
            warnings=warnings,
        )
    specs_rc, specs_out, specs_err = _run_subprocess(specs_build_cmd, project_dir, timeout=build_timeout)
    if specs_rc != 0:
        combined_build = "\n".join(p for p in (specs_out.strip(), specs_err.strip()) if p)
        errors.append(f"lake build (Specs) failed (rc={specs_rc}): {combined_build[:1000]}")
        return VerificationReport(
            accepted=False,
            sandboxed=use_bwrap,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=static_ok,
            errors=errors,
            warnings=warnings,
        )
    pinned_specs_oleans = _snapshot_specs_build_artifacts(project_dir)
    pinned_dep_oleans = _snapshot_local_dep_build_artifacts(project_dir)

    proofs_build_cmd = _maybe_sandbox_cmd(
        _lake_cmd(config, "build", "Proofs.Solution", forbidden_root=project_dir),
        project_dir,
        use_bwrap=use_bwrap,
        writable_local_deps=True,
    )
    build_rc, build_out, build_err = _run_subprocess(proofs_build_cmd, project_dir, timeout=build_timeout)
    build_ok = build_rc == 0
    if not build_ok:
        combined_build = "\n".join(p for p in (build_out.strip(), build_err.strip()) if p)
        errors.append(f"lake build failed (rc={build_rc}): {combined_build[:1000]}")
        return VerificationReport(
            accepted=False,
            sandboxed=use_bwrap,
            build_ok=False,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=static_ok,
            errors=errors,
            warnings=warnings,
        )

    # 1B. Re-verify frozen manifest, `.specs_manifest.json`, compiled `Specs` `.olean` artifacts,
    #     Phase-1 local dependency `.olean` artifacts, and all audited `.lean` files AFTER build.
    post_build_violations = verify_specs_manifest(
        project_dir,
        expected_digests=pinned_spec_digests,
        allow_missing_manifest=False,
    )
    post_specs_oleans = _snapshot_specs_build_artifacts(project_dir)
    if post_specs_oleans != pinned_specs_oleans:
        post_build_violations.append(
            "Compiled `Specs` build artifacts (`.olean`/`.trace`) were modified during `Proofs.Solution` build."
        )
    post_dep_oleans = _snapshot_local_dep_build_artifacts(project_dir)
    for dep_key, pre_map in pinned_dep_oleans.items():
        post_map = post_dep_oleans.get(dep_key, {})
        for rel, pre_hash in pre_map.items():
            if post_map.get(rel) != pre_hash:
                post_build_violations.append(
                    f"Phase-1 local dependency artifact `{rel}` in `{dep_key}` was modified/deleted during `Proofs.Solution` build."
                )
    for dep_key, post_map in post_dep_oleans.items():
        if any(val == "<symlink>" for val in post_map.values()):
            post_build_violations.append(
                f"Symlink/junction appeared in local dependency build artifacts under `{dep_key}`."
            )
    if pre_manifest_hash is not None:
        if (
            is_symlink_or_junction(manifest_disk)
            or not manifest_disk.is_file()
            or _sha256_file(manifest_disk) != pre_manifest_hash
        ):
            post_build_violations.append("`.specs_manifest.json` was modified or deleted during `lake build`.")
    post_proof_digests, post_links = _snapshot_workspace_proof_digests(project_dir)
    if post_links or post_links != pre_links:
        post_build_violations.append(f"Symlink/junction appeared during `lake build`: {post_links}")
    if post_proof_digests != pre_proof_digests:
        post_build_violations.append("Workspace `.lean` files changed during `lake build`.")
    if post_build_violations:
        errors.extend([f"POST_BUILD_TOCTOU: {v}" for v in post_build_violations])
        return VerificationReport(
            accepted=False,
            sandboxed=use_bwrap,
            build_ok=True,
            comparator_ok=False,
            check_ok=False,
            static_audit_ok=False,
            errors=errors,
            warnings=warnings,
        )

    extra_flags: list[str] = ["--json"]
    if config.paranoid_kernels:
        extra_flags.append("--paranoid")
    if not has_bwrap:
        extra_flags.append("--inadvisably-no-sandbox")
        warnings.append(
            "Running verification without Linux bubblewrap (`bwrap`) sandbox (--inadvisably-no-sandbox). "
            "For untrusted Lean workspaces, set `require_sandbox = true` on Linux (`bwrap`) or run inside an isolated container."
        )
    elif not config.require_sandbox:
        warnings.append(
            "OS sandboxing disabled (`require_sandbox = false`); enable `require_sandbox = true` when verifying untrusted workspaces."
        )

    comp_json: dict = {}
    check_json: dict = {}
    axioms_used: list[str] = []
    startup_failure = False
    used_native_bwrap_for_local_deps = False

    # Lean 4.37's built-in `lake comparator` / `lake check` `bwrap` masks `/tmp` and `/home`
    # without re-binding external `type: "path"` dependencies. For workspaces with audited local
    # `path` dependencies on Linux `bwrap` hosts, run our native `leanchecker` + transitive
    # `Lean.importModules` comparator directly inside `paper2lean`'s `bwrap` (`ro_lake=True`,
    # `--ro-bind` on workspace + `.lake` + every audited local `path` dep, `--unshare-net`).
    if has_bwrap and _collect_local_require_dep_dirs(project_dir):
        used_native_bwrap_for_local_deps = True
        warnings.append(
            "Workspace uses external local `path` dependencies; verified via `bwrap`-sandboxed "
            "`leanchecker` + transitive `Lean.importModules` kernel comparator (Lake's built-in "
            "`lake comparator`/`lake check` sandbox masks `/tmp` and `/home` external path deps)."
        )
        comparator_ok, check_ok, axioms_used, fb_errors = _run_native_kernel_comparator_and_check(
            project_dir, config, comp_cfg, use_bwrap=use_bwrap
        )
        errors.extend(fb_errors)
    else:
        comp_rc, comp_out, comp_err = _run_subprocess(
            _lake_cmd(config, "comparator", "--config", "comparator.json", *extra_flags, forbidden_root=project_dir),
            project_dir,
            timeout=300,
        )
        check_rc, check_out, check_err = _run_subprocess(
            _lake_cmd(config, "check", *extra_flags, forbidden_root=project_dir), project_dir, timeout=300
        )

        comp_json = _parse_last_json_object(comp_out)
        check_json = _parse_last_json_object(check_out)

        explicit_rejection = (
            comp_rc == 1
            or check_rc == 1
            or comp_json.get("judgement") == "rejected"
            or check_json.get("judgement") == "rejected"
        )
        startup_failure = (comp_rc == 2 or check_rc == 2) and not explicit_rejection

        if startup_failure and not config.require_sandbox:
            warnings.append(
                "lake comparator/check could not start on this host (rc=2); "
                "verified via native Lean 4 core `leanchecker` + transitive `Lean.importModules` kernel comparator."
            )
            comparator_ok, check_ok, axioms_used, fb_errors = _run_native_kernel_comparator_and_check(
                project_dir, config, comp_cfg, use_bwrap=False
            )
            errors.extend(fb_errors)
        else:
            comparator_ok = comp_rc == 0 and comp_json.get("judgement") == "accepted"
            if not comparator_ok:
                errors.append(
                    f"lake comparator rejected (rc={comp_rc}): {(comp_out or comp_err).strip()[:1000]}"
                )
            check_ok = check_rc == 0 and check_json.get("judgement") == "accepted"
            if not check_ok:
                errors.append(
                    f"lake check rejected (rc={check_rc}): {(check_out or check_err).strip()[:1000]}"
                )
            if config.require_sandbox:
                if comp_json.get("sandboxed") is not True:
                    comparator_ok = False
                    errors.append("require_sandbox=true but `lake comparator` did not report `sandboxed: true`.")
                if check_json.get("sandboxed") is not True:
                    check_ok = False
                    errors.append("require_sandbox=true but `lake check` did not report `sandboxed: true`.")
            sanity_errs = _verify_sanity_module(project_dir, config, use_bwrap=use_bwrap)
            if sanity_errs:
                check_ok = False
                errors.extend(sanity_errs)

            ax_str = _extract_check_axioms_string(check_json)
            found_axioms: set[str] = set()
            for m in re.finditer(r"Uses axioms:\s*([^\n]+)", ax_str):
                for a in m.group(1).split(","):
                    if a.strip():
                        found_axioms.add(a.strip())
            axioms_used = sorted(found_axioms)

    forbidden_axioms = [a for a in axioms_used if a not in set(config.permitted_axioms)]
    if forbidden_axioms:
        errors.append(f"Forbidden axioms detected: {forbidden_axioms}")
        check_ok = False

    kernel_verdicts: dict[str, str] = {
        "lean4_primary": "PASS" if (build_ok and comparator_ok and check_ok) else "FAIL"
    }

    # Multi-kernel cross-check (Thomas Hales / Kevin Buzzard Question 4):
    # run any configured independent external Lean 4 kernels (allowlisted binary + args, resolved
    # strictly from explicit absolute PATH entries outside workspace, via `lake env`, `.lake` ro-bind).
    extra_kernels_ok = True
    proj_resolved = project_dir.resolve()
    if config.extra_kernels and build_ok and comparator_ok and check_ok:
        toolchain_bin = _resolve_toolchain_bin_dir(config, proj_resolved)
        extra_search = (toolchain_bin,) if toolchain_bin is not None else ()
        for idx, raw_kcmd in enumerate(config.extra_kernels):
            klabel = f"extra_kernel_{idx + 1}"
            try:
                kcmd = validate_extra_kernel_argv(raw_kcmd, "verification.extra_kernels")
            except ValueError as exc:
                kernel_verdicts[klabel] = "ERROR (invalid kernel argv)"
                errors.append(str(exc))
                extra_kernels_ok = False
                continue
            exe_raw = kcmd[0]
            stem = exe_raw[:-4].lower() if exe_raw.lower().endswith(".exe") else exe_raw.lower()
            klabel = stem if stem not in kernel_verdicts else f"{stem}_{idx + 1}"
            if stem == "nanoda_bin":
                if not _is_safe_workspace_rel_file(proj_resolved, kcmd[1]):
                    kernel_verdicts[klabel] = "ERROR (invalid nanoda target)"
                    errors.append(f"Invalid `nanoda_bin` export file target inside workspace: `{kcmd[1]}`.")
                    extra_kernels_ok = False
                    continue
            exe_path = _resolve_binary_on_explicit_path(exe_raw, proj_resolved, extra_search_dirs=extra_search)
            if exe_path is None:
                kernel_verdicts[klabel] = "ERROR (binary not found)"
                errors.append(
                    f"Configured extra kernel `{exe_raw}` not found in toolchain bin or explicit PATH (CWD/workspace binaries are ignored)."
                )
                extra_kernels_ok = False
                continue
            full_kcmd = _lake_cmd(config, "env", str(exe_path), *kcmd[1:], forbidden_root=proj_resolved)
            run_kcmd = _maybe_sandbox_cmd(full_kcmd, project_dir, use_bwrap=use_bwrap, ro_lake=True)
            k_rc, k_out, k_err = _run_subprocess(run_kcmd, project_dir, timeout=300)
            if k_rc == 0:
                kernel_verdicts[klabel] = "PASS"
            else:
                kernel_verdicts[klabel] = f"FAIL (rc={k_rc})"
                errors.append(
                    f"External kernel `{klabel}` rejected (rc={k_rc}): "
                    f"{(k_err or k_out).strip()[:400]}"
                )
                extra_kernels_ok = False

    if used_native_bwrap_for_local_deps:
        sandbox_verified = bool(use_bwrap)
    else:
        sandbox_verified = bool(comp_json.get("sandboxed", False)) and bool(
            check_json.get("sandboxed", False) if not startup_failure else False
        )
    accepted = static_ok and build_ok and comparator_ok and check_ok and extra_kernels_ok
    return VerificationReport(
        accepted=accepted,
        sandboxed=sandbox_verified,
        build_ok=build_ok,
        comparator_ok=comparator_ok,
        check_ok=check_ok,
        static_audit_ok=static_ok,
        axioms_used=axioms_used,
        errors=errors,
        warnings=warnings,
        raw_comparator_json=comp_json,
        raw_check_json=check_json,
        kernel_verdicts=kernel_verdicts,
    )
