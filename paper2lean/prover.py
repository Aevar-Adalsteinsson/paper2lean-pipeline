"""Stage 5: Pluggable Tiered Prover Architecture (Single-Machine MVP + Extensible Backend).

Tier 0: Native Lean 4 symbolic fast-path (`grind`, `omega`, `simp`, `decide`, `rfl`) - 0 LLM cost.
Tier 2: Pluggable frontier coding/reasoning backend (`cli_agent` via stdin/file w/ lean-lsp-mcp or
        `openai_compat` HTTP) with bounded compiler-feedback repair turns, strict single-declaration
        hygiene, sandbox enforcement when `require_sandbox=True`, and line-anchored `#print axioms`.
Tier 3: Interactive escalation (callback or stdin fallback) in `interactive` mode, or recorded
        escalation in `autonomous` mode.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
from typing import Callable
import urllib.error
import urllib.parse
import urllib.request

from .config import PipelineConfig
from .formalizer import (
    _sha256_file,
    is_reparse_or_escape,
    is_symlink_or_junction,
    verify_specs_manifest,
)
from .lean_syntax import (
    count_top_level_declarations,
    extract_declared_name,
    is_definitional_decl,
    is_valid_lean_ident,
    normalize_guillemets,
    split_declaration_head,
    strip_lean_comments,
)
from .models import NodeKind, NodeStatus, PaperDAG, PaperNode, PipelineMode
from .verifier import (
    _check_lake_dir_safe,
    _collect_local_require_dep_map,
    _has_reparse_prefix,
    _lake_cmd,
    _maybe_sandbox_cmd,
    _resolve_bwrap_binary,
    _resolve_cli_executable,
    _resolve_toolchain_bin_dir,
    _run_subprocess,
    _validate_workspace_lake_config,
    _workspace_declares_mathlib_transitively,
    audit_lean_source_text,
    extract_frozen_require_import_prefixes,
)

_ORIG_SUBPROCESS_RUN = subprocess.run
_WORKSPACE_LEAN_ENV_LOCK = threading.Lock()
_WORKSPACE_LEAN_ENV_CACHE: dict[tuple[str, int, int, int, int, str], tuple[Path, str, str]] = {}


def _stat_mtime_ns(path: Path) -> int:
    try:
        return path.stat().st_mtime_ns
    except OSError:
        return 0


def _build_lean_probe_cmd_and_env(
    project_dir: Path,
    config: PipelineConfig,
    rel_probe: Path,
    *,
    use_bwrap: bool,
) -> tuple[list[str], dict[str, str] | None]:
    """Build a Lean probe command, bypassing `elan`/`lake` startup overhead when `Specs.Defs` is built.

    Falls back to `_lake_cmd(config, "lean", ...)` whenever `subprocess.run` is mocked, `Specs.Defs`
    has not been built yet, or `LEAN_PATH` resolution fails.
    """
    is_mocked = subprocess.run is not _ORIG_SUBPROCESS_RUN
    if not is_mocked:
        defs_olean = project_dir / ".lake" / "build" / "lib" / "lean" / "Specs" / "Defs.olean"
        defs_mtime = _stat_mtime_ns(defs_olean)
        if defs_mtime > 0:
            cache_key = (
                str(project_dir),
                _stat_mtime_ns(project_dir / "lakefile.toml"),
                _stat_mtime_ns(project_dir / "lakefile.lean"),
                _stat_mtime_ns(project_dir / "lake-manifest.json"),
                defs_mtime,
                config.lean_toolchain,
            )
            with _WORKSPACE_LEAN_ENV_LOCK:
                cached = _WORKSPACE_LEAN_ENV_CACHE.get(cache_key)
            if cached is None:
                bin_dir = _resolve_toolchain_bin_dir(config, project_dir)
                if bin_dir is not None:
                    lean_exe = bin_dir / ("lean.exe" if os.name == "nt" else "lean")
                    try:
                        lean_res = lean_exe.resolve()
                        outside_proj = lean_res != project_dir and not lean_res.is_relative_to(project_dir)
                    except OSError:
                        outside_proj = False
                    if lean_exe.is_file() and not is_symlink_or_junction(lean_exe) and outside_proj:
                        probe_env_cmd = _maybe_sandbox_cmd(
                            _lake_cmd(
                                config,
                                "env",
                                sys.executable,
                                "-c",
                                "import json, os; print(json.dumps({'p': os.environ.get('LEAN_PATH', ''), 's': os.environ.get('LEAN_SRC_PATH', '')}))",
                                forbidden_root=project_dir,
                            ),
                            project_dir,
                            use_bwrap=use_bwrap,
                        )
                        rc_e, out_e, _err_e = _run_subprocess(probe_env_cmd, project_dir, timeout=30)
                        if rc_e == 0:
                            for ln in reversed(out_e.splitlines()):
                                ln = ln.strip()
                                if ln.startswith("{") and ln.endswith("}"):
                                    try:
                                        payload = json.loads(ln)
                                    except json.JSONDecodeError:
                                        continue
                                    lp = payload.get("p", "")
                                    sp = payload.get("s", "")
                                    if isinstance(lp, str) and lp:
                                        cached = (lean_exe, lp, sp if isinstance(sp, str) else "")
                                        with _WORKSPACE_LEAN_ENV_LOCK:
                                            _WORKSPACE_LEAN_ENV_CACHE[cache_key] = cached
                                    break
            if cached is not None:
                lean_exe, lp, sp = cached
                env = os.environ.copy()
                env["LEAN_PATH"] = lp
                if sp:
                    env["LEAN_SRC_PATH"] = sp
                bin_str = str(lean_exe.parent)
                cur_path = env.get("PATH", "")
                if cur_path:
                    env["PATH"] = f"{bin_str}{os.pathsep}{cur_path}"
                else:
                    env["PATH"] = bin_str
                cmd = _maybe_sandbox_cmd(
                    [str(lean_exe), str(rel_probe)],
                    project_dir,
                    use_bwrap=use_bwrap,
                )
                return cmd, env

    cmd = _maybe_sandbox_cmd(
        _lake_cmd(
            config,
            "lean",
            str(rel_probe),
            forbidden_root=project_dir,
            allow_mock_fallback=is_mocked,
        ),
        project_dir,
        use_bwrap=use_bwrap,
    )
    return cmd, None


def _exec_subprocess(
    cmd: list[str],
    cwd: Path,
    timeout: int,
    stdin_text: str | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str]:
    """Run via `_run_subprocess` (process-tree cleanup), preserving `mock.patch('subprocess.run')`."""
    if subprocess.run is not _ORIG_SUBPROCESS_RUN:
        try:
            kwargs: dict = {
                "cwd": cwd,
                "input": stdin_text,
                "capture_output": True,
                "text": True,
                "encoding": "utf-8",
                "errors": "replace",
                "timeout": timeout,
                "check": False,
            }
            if env is not None:
                kwargs["env"] = env
            proc = subprocess.run(cmd, **kwargs)
            return proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired:
            return 124, "", f"Command timed out after {timeout}s"
        except OSError as exc:
            return 127, "", f"Failed to execute command: {exc}"
    return _run_subprocess(cmd, cwd, timeout=timeout, stdin_text=stdin_text, env=env)


class WorkspaceTamperError(RuntimeError):
    """Fail-closed exception raised immediately when a CLI backend tampers with workspace or packages."""


# Scope-altering, `#`-command, or trace-spoofing tokens banned in a single-theorem candidate.
# Note: `(?<!\.)\btrace\b` bans the `trace "..."` tactic while allowing `Matrix.trace`;
# `Macro.trace` and `trace_goal` are explicitly banned even when dot-qualified.
# `#[A-Za-z_]\w*` bans all `#`-commands (`#print`, `#guard_msgs`, `#exit`) without matching `#[...]`.
_BANNED_CANDIDATE_TOKENS_RE = re.compile(
    r"(?:(?<!\.)\b(?:import|namespace|with_weak_namespace|set_option|section|end|open|variable|"
    r"universes?|attribute|notation|notation3|infix|infixl|infixr|prefix|postfix|export|trace_state|"
    r"dbg_trace|trace|declare_syntax_cat|binder_predicate|declare_simp_like_tactic|run_elab|"
    r"run_meta|grind_propagator|builtin_grind_propagator|register_sym_simp|register_sym_dsimp|"
    r"set_library_suggestions|throwNamedError|throwNamedErrorAt|logNamedError|logNamedErrorAt|"
    r"logNamedWarning|logNamedWarningAt)\b"
    r"|\bregister_try\?_tactic\b|\bMacro\.trace\b|\btrace_goal\b|\btrace\.profiler\.output\b"
    r"|#[A-Za-z_]\w*)"
)
_TRAILING_IN_RE = re.compile(r"\bin\s*$")


_LAKE_NOISE_LINE_RE = re.compile(
    r"^(?:[⚠✔ℹ✖]\s*\[\d+/\d+\]\s*(?:Replayed|Built|Running)\b"
    r"|warning:.*designed for use with the module system"
    r"|info:.*Replayed\b)"
)


def _extract_relevant_lean_diag(raw_diag: str, max_chars: int = 1500) -> str:
    """Strip Lake replay / module-system warning noise and prioritize actual Lean `error:` blocks."""
    text = (raw_diag or "").strip()
    if not text:
        return ""
    lines = [ln for ln in text.splitlines() if not _LAKE_NOISE_LINE_RE.match(ln.strip())]
    if not lines:
        lines = text.splitlines()
    # Start from the first compiler `error:` line when present so repair prompts never lose the error
    for idx, ln in enumerate(lines):
        if "error:" in ln.lower() or ln.lstrip().startswith("error "):
            focused = "\n".join(lines[idx:]).strip()
            return focused[:max_chars] if len(focused) > max_chars else focused
    joined = "\n".join(lines).strip()
    return joined[-max_chars:] if len(joined) > max_chars else joined


def _extract_signature_head(spec_code: str) -> str:
    return split_declaration_head(spec_code)


def _validate_candidate_hygiene(
    candidate: str,
    expected_name: str,
    expected_head: str,
    extra_allowed_imports: tuple[str, ...] = (),
) -> list[str]:
    """Reject scope pollution, multi-declaration smuggling, cheats, or altered signatures."""
    cleaned = normalize_guillemets(strip_lean_comments(candidate))
    issues: list[str] = []

    if _BANNED_CANDIDATE_TOKENS_RE.search(cleaned) or _TRAILING_IN_RE.search(cleaned):
        issues.append(
            "Candidate contains forbidden scope, `#`-command, trailing `in`, or trace command."
        )

    decl_count = count_top_level_declarations(candidate)
    if decl_count != 1:
        issues.append(f"Candidate must contain exactly 1 top-level declaration, found {decl_count}.")

    declared = extract_declared_name(candidate)
    if declared != expected_name:
        issues.append(f"Expected declaration `{expected_name}`, got `{declared}`.")

    cand_head = re.sub(r"\s+", " ", strip_lean_comments(split_declaration_head(candidate))).strip()
    exp_head = re.sub(r"\s+", " ", strip_lean_comments(expected_head)).strip()
    if cand_head != exp_head:
        issues.append(f"Signature head mismatch.\nExpected: {exp_head}\nGot:      {cand_head}")

    issues.extend(
        audit_lean_source_text(
            candidate,
            expected_name,
            enforce_import_allowlist=True,
            extra_allowed_imports=extra_allowed_imports,
        )
    )
    return issues


def _resolve_extra_allowed_imports(project_dir: Path, config: PipelineConfig) -> tuple[str, ...]:
    return tuple(
        dict.fromkeys(
            [
                *config.allowed_import_prefixes,
                *extract_frozen_require_import_prefixes(project_dir),
            ]
        )
    )


def _check_lean_snippet(
    project_dir: Path,
    config: PipelineConfig,
    prior_declarations: list[str],
    candidate_decl: str,
    expected_name: str,
    expected_head: str,
    timeout_s: int,
) -> tuple[bool, str]:
    """Typecheck a candidate theorem proof + verify line-anchored `_root_.<name>` axiom cleanliness."""
    project_dir = project_dir.resolve()
    extra_allowed = _resolve_extra_allowed_imports(project_dir, config)
    hygiene_errors = _validate_candidate_hygiene(
        candidate_decl, expected_name, expected_head, extra_allowed_imports=extra_allowed
    )
    if hygiene_errors:
        return False, "Hygiene/signature check failed: " + "; ".join(hygiene_errors)

    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return False, "require_sandbox=true but Linux `bwrap` is unavailable for Lean probe."

    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return False, "Unsafe workspace Lake config: " + "; ".join(cfg_errs[:4])
    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)

    permitted_set = set(config.permitted_axioms)
    content_lines = [
        "import Specs.Defs",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "",
        *prior_declarations,
        "",
        candidate_decl,
        "",
        f"#print axioms _root_.{expected_name}",
        "",
    ]
    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix=".lean",
        dir=probe_dir,
        prefix="_p2l_probe_",
        delete=False,
        encoding="utf-8",
    ) as tmp:
        tmp.write("\n".join(content_lines))
        tmp_path = Path(tmp.name)

    try:
        rel_probe = tmp_path.relative_to(project_dir)
        cmd, probe_env = _build_lean_probe_cmd_and_env(
            project_dir,
            config,
            rel_probe,
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        eff_timeout = max(timeout_s, max(90, config.tier0_timeout_seconds * 2)) if uses_mathlib else timeout_s
        rc, stdout_str, stderr_str = _exec_subprocess(
            cmd, project_dir, timeout=eff_timeout, env=probe_env
        )
        diag = (stderr_str + "\n" + stdout_str).strip()
        if rc == 124:
            return False, f"Lean elaboration timed out after {eff_timeout}s"
        if rc != 0:
            return False, diag
        if re.search(r"declaration uses ['`\"]sorry['`\"]", diag) or "sorryAx" in diag:
            return False, f"Candidate uses sorry/sorryAx:\n{diag}"

        # Strictly parse line-anchored `#print axioms` output across stdout lines (and verify LAST match)
        no_ax_re = re.compile(
            rf"^'(?:_root_\.)?{re.escape(expected_name)}'\s+does not depend on any axioms\s*$"
        )
        dep_ax_re = re.compile(
            rf"^'(?:_root_\.)?{re.escape(expected_name)}'\s+depends on axioms:\s*\[([^\]]+)\]\s*$"
        )
        stdout_lines = [ln.strip() for ln in stdout_str.splitlines() if ln.strip()]
        if not stdout_lines:
            return False, f"Missing `#print axioms` output for `{expected_name}`:\n{diag}"

        matched_any = False
        for ln in stdout_lines:
            dm = dep_ax_re.match(ln)
            if dm:
                matched_any = True
                used = [a.strip() for a in dm.group(1).split(",") if a.strip()]
                bad = [a for a in used if a not in permitted_set]
                if bad:
                    return False, f"Candidate uses forbidden axiom(s): {bad}"
            elif no_ax_re.match(ln):
                matched_any = True

        # The final stdout line must be the `#print axioms` confirmation itself
        last_line = stdout_lines[-1]
        if not matched_any or not (dep_ax_re.match(last_line) or no_ax_re.match(last_line)):
            return False, f"Final stdout line did not confirm clean axioms for `{expected_name}`:\n{diag}"
        return True, diag
    except subprocess.TimeoutExpired:
        return False, f"Lean elaboration timed out after {timeout_s}s"
    except OSError as exc:
        return False, f"Failed to execute Lean probe: {exc}"
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


def _rename_decl_head_for_batch(head: str, expected_name: str, alias_name: str) -> str | None:
    """Replace the declaration keyword+name in `head` with `theorem <alias_name>` for batch probing."""
    pat = re.compile(
        rf"(\b(?:theorem|lemma)\s+)(?:«{re.escape(expected_name)}»|{re.escape(expected_name)})(?![\w'!?])"
    )
    renamed, count = pat.subn(rf"\1{alias_name}", head, count=1)
    return renamed if count == 1 else None


def _batch_screen_tier0(
    project_dir: Path,
    config: PipelineConfig,
    prior_declarations: list[str],
    head: str,
    expected_name: str,
    candidates: list[tuple[str, str, str]],
) -> tuple[list[int] | None, str]:
    """Screen all Tier-0 candidates in ONE `lake lean` invocation.

    Returns `(passing_indices, diag_hint)`. `passing_indices` is `None` if batch screening could
    not run cleanly (e.g., timeout or un-renamable head) so the caller falls back to sequential probes.
    """
    if len(candidates) <= 1:
        return None, ""
    project_dir = project_dir.resolve()
    if not is_valid_lean_ident(expected_name):
        return None, f"Invalid expected declaration name `{expected_name!r}`."
    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return None, ""

    extra_allowed = _resolve_extra_allowed_imports(project_dir, config)
    for idx, (_tac, cand_decl, _body) in enumerate(candidates):
        if _validate_candidate_hygiene(
            cand_decl, expected_name, head, extra_allowed_imports=extra_allowed
        ):
            return None, f"Batch candidate {idx} failed static hygiene check."
    for pdecl in prior_declarations:
        if audit_lean_source_text(
            pdecl, "batch-prior", enforce_import_allowlist=True, extra_allowed_imports=extra_allowed
        ):
            return None, "Prior declaration failed static audit before batch screening."

    renamed_blocks: list[str] = []
    for idx, (_tac, _cand_decl, body) in enumerate(candidates):
        alias = f"_p2l_t0_{idx}"
        rhead = _rename_decl_head_for_batch(head, expected_name, alias)
        if rhead is None:
            return None, ""
        renamed_blocks.append(f"{rhead} := by\n{body}\n#print axioms _root_.{alias}\n")

    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return None, "Unsafe workspace Lake config: " + "; ".join(cfg_errs[:4])
    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)
    content = "\n".join(
        [
            "import Specs.Defs",
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            "",
            *prior_declarations,
            "",
            *renamed_blocks,
        ]
    )
    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix=".lean",
        dir=probe_dir,
        prefix="_p2l_batch_",
        delete=False,
        encoding="utf-8",
    ) as tmp:
        tmp.write(content)
        tmp_path = Path(tmp.name)

    try:
        rel_probe = tmp_path.relative_to(project_dir)
        batch_timeout = max(config.tier0_timeout_seconds, min(60, config.tier0_timeout_seconds * 2))
        cmd, probe_env = _build_lean_probe_cmd_and_env(
            project_dir,
            config,
            rel_probe,
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        rc, stdout_str, _stderr_str = _exec_subprocess(
            cmd, project_dir, timeout=batch_timeout, env=probe_env
        )
        if rc in {124, 127}:
            return None, ""
        permitted_set = set(config.permitted_axioms)
        no_ax_re = re.compile(
            r"^'(?:_root_\.)?_p2l_t0_(\d+)'\s+does not depend on any axioms\s*$"
        )
        dep_ax_re = re.compile(
            r"^'(?:_root_\.)?_p2l_t0_(\d+)'\s+depends on axioms:\s*\[([^\]]+)\]\s*$"
        )
        passing: list[int] = []
        seen_any_axiom_line = False
        first_err = ""
        for raw_ln in stdout_str.splitlines():
            ln = raw_ln.strip()
            if not ln:
                continue
            if not first_err and ": error" in ln:
                first_err = ln.split(": error", 1)[1].lstrip(": ")[:200]
            m_no = no_ax_re.match(ln)
            if m_no:
                seen_any_axiom_line = True
                idx = int(m_no.group(1))
                if 0 <= idx < len(candidates) and idx not in passing:
                    passing.append(idx)
                continue
            m_dep = dep_ax_re.match(ln)
            if m_dep:
                seen_any_axiom_line = True
                idx = int(m_dep.group(1))
                used = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
                if (
                    0 <= idx < len(candidates)
                    and all(a in permitted_set for a in used)
                    and idx not in passing
                ):
                    passing.append(idx)
        # If Lean crashed before printing any `#print axioms` line, fall back to sequential probes
        if not seen_any_axiom_line:
            return None, first_err
        return passing, first_err
    except (subprocess.TimeoutExpired, OSError):
        return None, ""
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


def _snapshot_workspace_lean_files(
    project_dir: Path,
) -> tuple[dict[Path, str], list[str], str | None]:
    """Record SHA-256 digests of all `.lean` files, any symlinks/NTFS junctions outside top-level
    `.lake/`, and the SHA-256 digest of `Proofs.lean` (if present).

    Prunes symlink/junction directories so `os.walk` never traverses outside `project_dir` on
    Windows/Python 3.11.
    """
    files: dict[Path, str] = {}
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
            rel = fp.relative_to(project_dir)
            if is_symlink_or_junction(fp):
                links.append(str(rel))
                continue
            if fname.lower().endswith(".lean"):
                try:
                    files[rel] = _sha256_file(fp) if fp.is_file() else "<non-file>"
                except OSError:
                    files[rel] = "<unreadable>"
    proofs_root = project_dir / "Proofs.lean"
    proofs_root_hash: str | None = None
    if proofs_root.is_file() and not is_symlink_or_junction(proofs_root):
        try:
            proofs_root_hash = _sha256_file(proofs_root)
        except OSError:
            proofs_root_hash = "<unreadable>"
    return files, sorted(links), proofs_root_hash


_WIN_REPARSE_LINK_TAGS_PROVER: frozenset[int] = frozenset({0xA0000003, 0xA000000C})
_PKG_CONFIG_FILENAMES: frozenset[str] = frozenset(
    {"lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}
)
_PKG_SYMLINK_FORBIDDEN_EXTS: tuple[str, ...] = (
    ".lean",
    ".olean",
    ".ilean",
    ".c",
    ".o",
    ".so",
    ".dll",
    ".dylib",
)
_FULL_HASH_FILE_LIMIT: int = 2000


def _collect_imported_mathlib_olean_rels(project_dir: Path) -> set[Path]:
    """Return relative `.lake/packages/` paths for Mathlib `.olean`s directly imported by `Specs/Defs.lean`."""
    defs_p = project_dir / "Specs" / "Defs.lean"
    if not defs_p.is_file() or is_reparse_or_escape(defs_p, project_dir / "Specs"):
        return set()
    rels: set[Path] = set()
    try:
        text = defs_p.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return set()
    for m in re.finditer(r"^\s*import\s+(Mathlib(?:\.[A-Za-z0-9_']+)*)\b", text, re.MULTILINE):
        mod = m.group(1)
        rel = Path("mathlib", ".lake", "build", "lib", "lean", *mod.split(".")).with_suffix(".olean")
        rels.add(rel)
    return rels


def _is_git_security_file(rel: Path) -> bool:
    """True for a regular `.git` pointer file, ALL top-level files inside `.git/` (`config`, `HEAD`,
    `index`, `commondir`, `gitdir`, `config.worktree`, `packed-refs`, etc.), `.git/hooks/*`,
    `.git/info/*`, `.git/refs/**`, and `.git/objects/info/*`."""
    parts_l = [p.lower() for p in rel.parts]
    if ".git" not in parts_l:
        return False
    git_idx = parts_l.index(".git")
    sub = parts_l[git_idx + 1 :]
    if not sub or len(sub) == 1:
        return True
    if sub[0] in {"hooks", "info", "refs"}:
        return True
    return len(sub) >= 2 and sub[0] == "objects" and sub[1] == "info"


def _snapshot_lake_packages_digests(project_dir: Path) -> tuple[dict[Path, str], list[str]]:
    """Fast `os.scandir()` integrity snapshot of `.lake/packages/` (handles Mathlib's 148k+ files in ~5s).

    - Rejects symlinks and Windows NTFS junctions on EVERY directory and file, including inside `.git/`.
    - Always computes full streaming SHA-256 for:
        (a) all Lake config files (`lakefile.*`, `lake-manifest.json`, `lean-toolchain`),
        (b) all `.git/config`, `.git/HEAD`, and `.git/hooks/*` files,
        (c) all directly-imported Mathlib `.olean`s referenced by `Specs/Defs.lean`, and
        (d) ALL regular files when the package tree contains `<= 2,000` files.
    - On large package trees (e.g., Mathlib with ~148,000 files / ~8 GB), records
      `(size, mtime_ns, ctime_ns, ino, win_attrs)` from `os.scandir()` with zero extra syscalls.
      (Note: for untrusted CLI agents on large trees, OS sandboxing via Linux `bwrap` or a
      container/VM remains the primary tamper/RCE boundary.)
    """
    lake_dir = project_dir / ".lake"
    if is_reparse_or_escape(lake_dir, project_dir):
        return {}, [".lake"]
    symlinks: list[str] = []
    digests: dict[Path, str] = {}

    pkg_dir = lake_dir / "packages"
    if is_reparse_or_escape(pkg_dir, lake_dir):
        return {}, [".lake/packages"]
    if pkg_dir.is_dir():
        entries: list[tuple[Path, str, os.stat_result]] = []
        git_entries: list[tuple[Path, str, os.stat_result]] = []
        pkg_dir_str = str(pkg_dir)
        stack: list[tuple[str, bool]] = [(pkg_dir_str, False)]

        while stack:
            cur, in_git = stack.pop()
            try:
                with os.scandir(cur) as it:
                    for entry in it:
                        rel = Path(os.path.relpath(entry.path, pkg_dir_str))
                        try:
                            if entry.is_symlink():
                                # Mirror `verifier.py`'s authenticated upstream doc-symlink policy
                                # (e.g. `batteries/docs/README.md -> ../README.md` on Linux/macOS):
                                # record target in `digests[rel]` only for nested non-code/non-config
                                # file symlinks staying inside `<pkg>`, so any new/modified/escaping/
                                # code/dir symlink still triggers tamper detection immediately.
                                rel_posix_l = rel.as_posix().lower()
                                allowed_doc_link = False
                                if (
                                    not in_git
                                    and len(rel.parts) >= 3
                                    and rel.parts[1].lower() != ".lake"
                                    and rel.name.lower() not in _PKG_CONFIG_FILENAMES
                                    and not rel_posix_l.endswith(_PKG_SYMLINK_FORBIDDEN_EXTS)
                                ):
                                    try:
                                        pkg_root_res = (pkg_dir / rel.parts[0]).resolve()
                                        link_res = Path(entry.path).resolve()
                                        if link_res.is_file() and link_res.is_relative_to(pkg_root_res):
                                            digests[rel] = f"SYMLINK:{os.readlink(entry.path)}"
                                            allowed_doc_link = True
                                    except OSError:
                                        allowed_doc_link = False
                                if not allowed_doc_link:
                                    symlinks.append(str(rel))
                                continue
                            st = entry.stat(follow_symlinks=False)
                            if os.name == "nt" and getattr(st, "st_reparse_tag", 0) in _WIN_REPARSE_LINK_TAGS_PROVER:
                                symlinks.append(str(rel))
                                continue
                        except OSError:
                            symlinks.append(str(rel))
                            continue
                        child_in_git = in_git or (entry.name.lower() == ".git")
                        if entry.is_dir(follow_symlinks=False):
                            # Inside `.git`, descend into hooks, info, refs/**, and objects/info (skipping pack blobs)
                            if not in_git:
                                stack.append((entry.path, child_in_git))
                            else:
                                parts_l = [p.lower() for p in rel.parts]
                                g_idx = parts_l.index(".git")
                                sub_d = parts_l[g_idx + 1 :]
                                if (
                                    sub_d[0] in {"hooks", "info", "refs"}
                                    or sub_d == ["objects"]
                                    or sub_d[:2] == ["objects", "info"]
                                ):
                                    stack.append((entry.path, child_in_git))
                        elif entry.is_file(follow_symlinks=False):
                            if child_in_git:
                                if _is_git_security_file(rel):
                                    git_entries.append((rel, entry.path, st))
                            else:
                                entries.append((rel, entry.path, st))
            except OSError:
                symlinks.append(os.path.relpath(cur, pkg_dir_str))

        full_hash_all = len(entries) <= _FULL_HASH_FILE_LIMIT
        imported_oleans = _collect_imported_mathlib_olean_rels(project_dir) if not full_hash_all else set()
        for rel, full_path, _st in git_entries:
            try:
                with open(full_path, "rb") as fh:
                    digests[rel] = hashlib.file_digest(fh, "sha256").hexdigest()
            except OSError:
                digests[rel] = "<unreadable>"
        for rel, full_path, st in entries:
            if full_hash_all or rel.name.lower() in _PKG_CONFIG_FILENAMES or rel in imported_oleans:
                try:
                    with open(full_path, "rb") as fh:
                        digests[rel] = hashlib.file_digest(fh, "sha256").hexdigest()
                except OSError:
                    digests[rel] = "<unreadable>"
            else:
                win_attr = getattr(st, "st_file_attributes", 0) if os.name == "nt" else 0
                digests[rel] = f"STAT:{st.st_size}:{st.st_mtime_ns}:{st.st_ctime_ns}:{st.st_ino}:{win_attr}"

    # Also snapshot `.lake/config/`, `.lake/cache/`, and `.lake/build/lib/lean/Specs*` so a CLI agent
    # cannot poison precompiled `lakefile.olean` / cache / compiled Specs artifacts
    for lake_sub in ("config", "cache"):
        sub_p = lake_dir / lake_sub
        if is_reparse_or_escape(sub_p, lake_dir):
            symlinks.append(f".lake/{lake_sub}")
            continue
        if sub_p.is_dir():
            for dp_str, dnames, fnames in os.walk(sub_p, followlinks=False):
                dp = Path(dp_str)
                kept_d: list[str] = []
                for d in sorted(dnames):
                    cand_d = dp / d
                    if is_reparse_or_escape(cand_d, dp):
                        symlinks.append(str(cand_d.relative_to(project_dir)))
                    else:
                        kept_d.append(d)
                dnames[:] = kept_d
                for fn in sorted(fnames):
                    fp = dp / fn
                    rel_k = Path("__lake__") / fp.relative_to(lake_dir)
                    if is_symlink_or_junction(fp):
                        symlinks.append(str(fp.relative_to(project_dir)))
                    elif fp.is_file():
                        try:
                            with open(fp, "rb") as fh:
                                digests[rel_k] = hashlib.file_digest(fh, "sha256").hexdigest()
                        except OSError:
                            digests[rel_k] = "<unreadable>"
    specs_lib = lake_dir / "build" / "lib" / "lean"
    if _has_reparse_prefix(lake_dir, ("build", "lib", "lean")):
        symlinks.append(".lake/build/lib/lean")
    elif specs_lib.is_dir():
            for dp_str, dnames, fnames in os.walk(specs_lib, followlinks=False):
                dp = Path(dp_str)
                kept_s: list[str] = []
                for d in sorted(dnames):
                    cand_d = dp / d
                    if is_reparse_or_escape(cand_d, dp):
                        symlinks.append(str(cand_d.relative_to(project_dir)))
                    else:
                        kept_s.append(d)
                dnames[:] = kept_s
                for fn in sorted(fnames):
                    fp = dp / fn
                    rel_lib = fp.relative_to(specs_lib).as_posix()
                    if not (rel_lib.lower().startswith("specs/") or rel_lib.lower().startswith("specs.")):
                        continue
                    rel_k = Path("__specs_build__") / fp.relative_to(specs_lib)
                    if is_symlink_or_junction(fp):
                        symlinks.append(str(fp.relative_to(project_dir)))
                    elif fp.is_file():
                        try:
                            with open(fp, "rb") as fh:
                                digests[rel_k] = hashlib.file_digest(fh, "sha256").hexdigest()
                        except OSError:
                            digests[rel_k] = "<unreadable>"

    # Also snapshot audited external local `path` `[[require]]` dependencies (sources, Lake configs,
    # and `<dep>/.lake/{config,cache,build/lib/lean}`) so CLI agents & Stage 3.5 refactors cannot
    # weaken imported local definitions or poison local dependency build caches.
    for dep_name, dep_dir in sorted(_collect_local_require_dep_map(project_dir).items()):
        if not dep_dir.is_dir():
            continue
        for dp_str, dnames, fnames in os.walk(dep_dir, followlinks=False):
            dp = Path(dp_str)
            if dp == dep_dir:
                dnames[:] = [d for d in sorted(dnames) if d != ".lake"]
            else:
                dnames.sort()
            kept_dep_d: list[str] = []
            for d in dnames:
                cand_d = dp / d
                if is_reparse_or_escape(cand_d, dp):
                    symlinks.append(f"dep:{dep_name}/{cand_d.relative_to(dep_dir).as_posix()}")
                else:
                    kept_dep_d.append(d)
            dnames[:] = kept_dep_d
            for fn in sorted(fnames):
                fp = dp / fn
                rel_dep = fp.relative_to(dep_dir)
                if is_symlink_or_junction(fp):
                    symlinks.append(f"dep:{dep_name}/{rel_dep.as_posix()}")
                    continue
                if (
                    fn.lower().endswith(".lean")
                    or (dp == dep_dir and fn.lower() in _PKG_CONFIG_FILENAMES)
                ) and fp.is_file():
                    rel_k = Path("__local_dep__") / dep_name / rel_dep
                    try:
                        with open(fp, "rb") as fh:
                            digests[rel_k] = hashlib.file_digest(fh, "sha256").hexdigest()
                    except OSError:
                        digests[rel_k] = "<unreadable>"
        dep_lake = dep_dir / ".lake"
        if is_reparse_or_escape(dep_lake, dep_dir):
            symlinks.append(f"dep:{dep_name}/.lake")
            continue
        for sub_rel in (Path("config"), Path("cache"), Path("build") / "lib" / "lean"):
            sub_p = dep_lake / sub_rel
            if _has_reparse_prefix(dep_lake, sub_rel.parts):
                symlinks.append(f"dep:{dep_name}/.lake/{sub_rel.as_posix()}")
                continue
            if not sub_p.exists():
                continue
            if sub_p.is_dir():
                for dp_str, dnames, fnames in os.walk(sub_p, followlinks=False):
                    dp = Path(dp_str)
                    kept_l: list[str] = []
                    for d in sorted(dnames):
                        cand_d = dp / d
                        if is_reparse_or_escape(cand_d, dp):
                            symlinks.append(f"dep:{dep_name}/.lake/{cand_d.relative_to(dep_lake).as_posix()}")
                        else:
                            kept_l.append(d)
                    dnames[:] = kept_l
                    for fn in sorted(fnames):
                        fp = dp / fn
                        rel_k = Path("__local_dep_lake__") / dep_name / fp.relative_to(dep_lake)
                        if is_symlink_or_junction(fp):
                            symlinks.append(f"dep:{dep_name}/.lake/{fp.relative_to(dep_lake).as_posix()}")
                        elif fp.is_file():
                            try:
                                with open(fp, "rb") as fh:
                                    digests[rel_k] = hashlib.file_digest(fh, "sha256").hexdigest()
                            except OSError:
                                digests[rel_k] = "<unreadable>"
    return digests, sorted(symlinks)


def _path_has_reparse_ancestor(project_dir: Path, rel: Path) -> bool:
    cur = project_dir
    for part in rel.parts:
        nxt = cur / part
        if is_reparse_or_escape(nxt, cur):
            return True
        cur = nxt
    return False


def _verify_and_cleanup_cli_side_effects(
    project_dir: Path,
    before_ws_state: tuple[dict[Path, str], list[str], str | None],
    before_pkg_state: tuple[dict[Path, str], list[str]],
    expected_digests: dict[str, str] | None,
) -> str | None:
    """Post-CLI-run integrity check (runs even after timeout) + safe cleanup of dropped `.lean` files."""
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        return f"CLI agent compromised `.lake` directory: {'; '.join(lake_viols)}"

    tamper = verify_specs_manifest(
        project_dir,
        expected_digests=expected_digests,
        allow_missing_manifest=(expected_digests is None),
    )
    if tamper:
        return f"CLI agent tampered with frozen workspace: {'; '.join(tamper)}"

    before_lean_files, before_ws_links, before_proofs_root_hash = before_ws_state
    after_lean_files, after_ws_links, after_proofs_root_hash = _snapshot_workspace_lean_files(
        project_dir
    )
    if after_ws_links or after_ws_links != before_ws_links:
        return (
            f"CLI agent planted or exposed symlink/junction(s) in workspace: {after_ws_links}"
        )
    if before_proofs_root_hash is not None and after_proofs_root_hash != before_proofs_root_hash:
        return "CLI agent tampered with `Proofs.lean`."

    new_lean_files = sorted(set(after_lean_files) - set(before_lean_files))
    if new_lean_files:
        for rel in new_lean_files:
            if _path_has_reparse_ancestor(project_dir, rel):
                continue
            try:
                (project_dir / rel).unlink(missing_ok=True)
            except OSError:
                pass
        return f"CLI agent dropped unexpected Lean file(s) into workspace: {[str(p) for p in new_lean_files]}"

    modified_lean_files = sorted(
        rel for rel, old_hash in before_lean_files.items() if after_lean_files.get(rel) != old_hash
    )
    if modified_lean_files:
        return (
            f"CLI agent modified or deleted existing Lean file(s) in workspace: "
            f"{[str(p) for p in modified_lean_files]}"
        )

    after_pkg_digests, after_pkg_symlinks = _snapshot_lake_packages_digests(project_dir)
    before_pkg_digests, before_pkg_symlinks = before_pkg_state
    if after_pkg_symlinks != before_pkg_symlinks or after_pkg_symlinks:
        return f"CLI agent planted or exposed symlink(s) in `.lake/packages/`: {after_pkg_symlinks}"
    if after_pkg_digests != before_pkg_digests:
        return "CLI agent tampered with `.lake/packages/` files or build artifacts."
    return None


def _extract_lean_code_block(text: str) -> str:
    """Extract the LAST fenced Lean (or plain) code block from LLM output."""
    if not text:
        return ""
    lean_blocks = re.findall(r"```lean4?\s*\n(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    if lean_blocks:
        return lean_blocks[-1].strip()
    plain_blocks = re.findall(r"```\s*\n(.*?)```", text, flags=re.DOTALL)
    return plain_blocks[-1].strip() if plain_blocks else ""


def _format_library_hints(node: PaperNode) -> str:
    clean_hits = [h for h in node.library_hits if h.axioms_clean]
    if not clean_hits:
        return "(none)"
    return "\n".join(
        f"- {h.library}:{h.declaration_name} : {h.signature} (source: {h.source_ref})"
        for h in clean_hits[:5]
    )


class ProverBackend(ABC):
    """Abstract interface for pluggable prover tiers (Tier 1/2)."""

    name: str = "abstract"

    @abstractmethod
    def prove_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        """Return (success, full_lean_declaration, diagnostic_note)."""

    def golf_proof(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        current_proof: str,
        linter_hints: str,
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        """Optional Stage 5.5 proof-shortening pass; returns `(improved, candidate_decl, note)`."""
        return False, current_proof, "Backend does not support LLM proof golfing."


class SymbolicOnlyBackend(ProverBackend):
    name = "symbolic_only"

    def prove_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        return False, "", "No neural backend configured (backend=symbolic_only)."


class CLIAgentBackend(ProverBackend):
    """Delegates proving to a local coding agent CLI (Claude Code, Codex, Gemini CLI) + MCP."""

    name = "cli_agent"

    def prove_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        if not config.cli_command:
            return False, "", "cli_command is empty in config."

        project_dir = project_dir.resolve()
        lake_viols = _check_lake_dir_safe(project_dir)
        if lake_viols:
            raise WorkspaceTamperError(
                f"Unsafe `.lake` directory before CLI proving: {'; '.join(lake_viols)}"
            )
        head = _extract_signature_head(node.lean_spec)
        last_diag = ""
        prompt_dir = project_dir / ".lake" / "p2l_prompts"
        prompt_dir.mkdir(parents=True, exist_ok=True)

        for turn in range(1, config.max_repair_turns + 1):
            prompt = (
                f"Prove the following Lean 4 declaration in workspace `{project_dir}`.\n"
                f"Paper statement (LaTeX): {node.latex_body}\n"
                f"Informal proof hint: {node.latex_proof or '(none)'}\n"
                f"Relevant retrieved library hits:\n{_format_library_hints(node)}\n\n"
                f"Already-proved upstream declarations:\n```lean\n"
                f"{chr(10).join(prior_declarations)}\n```\n\n"
                f"Required EXACT Lean signature:\n```lean\n{head} := by\n```\n"
                f"Rules: Do NOT edit Specs/, lakefile.toml, or comparator.json. Do NOT alter the "
                f"signature, and do NOT use `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, "
                f"`instance`, `import`, `namespace`, or `set_option`. Return ONLY a ```lean ... ``` "
                f"block containing the single theorem declaration.\n"
            )
            if last_diag:
                prompt += (
                    f"\nPrevious Lean compiler diagnostic (turn {turn - 1}):\n"
                    f"{_extract_relevant_lean_diag(last_diag, 1500)}\n"
                )

            with tempfile.NamedTemporaryFile(
                mode="w",
                suffix=".txt",
                dir=prompt_dir,
                prefix="_p2l_prompt_",
                delete=False,
                encoding="utf-8",
            ) as pf:
                pf.write(prompt)
                prompt_file = Path(pf.name)

            uses_file_arg = any(
                "{prompt_file}" in arg or "{prompt}" in arg for arg in config.cli_command
            )
            cmd = [
                arg.replace("{prompt_file}", str(prompt_file)).replace("{prompt}", str(prompt_file))
                for arg in config.cli_command
            ]
            try:
                cmd[0] = _resolve_cli_executable(
                    cmd[0],
                    forbidden_root=project_dir,
                    allow_mock_fallback=(subprocess.run is not _ORIG_SUBPROCESS_RUN),
                )
            except FileNotFoundError as exc:
                try:
                    if not _check_lake_dir_safe(project_dir) and not is_symlink_or_junction(prompt_file):
                        prompt_file.unlink(missing_ok=True)
                except OSError:
                    pass
                return False, "", str(exc)
            stdin_data = None if uses_file_arg else prompt
            before_lean_files = _snapshot_workspace_lean_files(project_dir)
            before_pkg_digests = _snapshot_lake_packages_digests(project_dir)

            try:
                rc, stdout_str, stderr_str = _exec_subprocess(
                    cmd, project_dir, timeout=180, stdin_text=stdin_data
                )
            finally:
                try:
                    if not _check_lake_dir_safe(project_dir) and not is_symlink_or_junction(prompt_file):
                        prompt_file.unlink(missing_ok=True)
                except OSError:
                    pass

            side_err = _verify_and_cleanup_cli_side_effects(
                project_dir, before_lean_files, before_pkg_digests, expected_digests
            )
            if side_err:
                raise WorkspaceTamperError(side_err)
            if rc in {124, 127}:
                return False, "", f"CLI agent invocation failed: {stderr_str}"

            if rc != 0:
                last_diag = (
                    f"CLI agent exited rc={rc}: {(stderr_str or stdout_str).strip()[:600]}"
                )
                continue

            candidate = _extract_lean_code_block(stdout_str)
            if not candidate:
                last_diag = f"Agent returned no ```lean``` code block. Stdout: {stdout_str[:400]}"
                continue

            ok, diag = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                candidate,
                expected_name=node.lean_name,
                expected_head=head,
                timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
            )
            if ok:
                return True, candidate, f"Solved by cli_agent on turn {turn}"
            last_diag = diag

        return (
            False,
            "",
            f"cli_agent exhausted {config.max_repair_turns} turns: "
            f"{_extract_relevant_lean_diag(last_diag, 400)}",
        )

    def golf_proof(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        current_proof: str,
        linter_hints: str,
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        if not config.cli_command:
            return False, current_proof, "cli_command is empty."
        project_dir = project_dir.resolve()
        lake_viols = _check_lake_dir_safe(project_dir)
        if lake_viols:
            raise WorkspaceTamperError(
                f"Unsafe `.lake` directory before CLI proof golf: {'; '.join(lake_viols)}"
            )
        head = _extract_signature_head(node.lean_spec)
        prompt_dir = project_dir / ".lake" / "p2l_prompts"
        prompt_dir.mkdir(parents=True, exist_ok=True)
        prompt = (
            f"Shorten and simplify the following ALREADY-VERIFIED Lean 4 proof in `{project_dir}`.\n"
            f"Do NOT change the theorem signature, do NOT use `sorry`/`admit`/`axiom`/`unsafe`.\n"
            f"Eliminate dead `have`/`let` steps, collapse redundant tactics (`grind`, `omega`, `simp`, "
            f"`rcases`), and reuse already-proved upstream declarations.\n\n"
            f"Already-proved upstream declarations:\n```lean\n{chr(10).join(prior_declarations)}\n```\n\n"
            f"Current working proof:\n```lean\n{current_proof}\n```\n"
            + (f"\nLean linter hints:\n{linter_hints[:1000]}\n" if linter_hints else "")
            + "\nReturn ONLY a single ```lean ... ``` block containing the strictly shorter theorem.\n"
        )
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".txt",
            dir=prompt_dir,
            prefix="_p2l_golf_",
            delete=False,
            encoding="utf-8",
        ) as pf:
            pf.write(prompt)
            prompt_file = Path(pf.name)
        uses_file_arg = any(
            "{prompt_file}" in arg or "{prompt}" in arg for arg in config.cli_command
        )
        cmd = [
            arg.replace("{prompt_file}", str(prompt_file)).replace("{prompt}", str(prompt_file))
            for arg in config.cli_command
        ]
        try:
            cmd[0] = _resolve_cli_executable(
                cmd[0],
                forbidden_root=project_dir,
                allow_mock_fallback=(subprocess.run is not _ORIG_SUBPROCESS_RUN),
            )
        except FileNotFoundError as exc:
            try:
                if not _check_lake_dir_safe(project_dir) and not is_symlink_or_junction(prompt_file):
                    prompt_file.unlink(missing_ok=True)
            except OSError:
                pass
            return False, current_proof, str(exc)
        before_lean_files = _snapshot_workspace_lean_files(project_dir)
        before_pkg_digests = _snapshot_lake_packages_digests(project_dir)
        try:
            rc, stdout_str, _stderr_str = _exec_subprocess(
                cmd,
                project_dir,
                timeout=120,
                stdin_text=None if uses_file_arg else prompt,
            )
        finally:
            try:
                if not _check_lake_dir_safe(project_dir) and not is_symlink_or_junction(prompt_file):
                    prompt_file.unlink(missing_ok=True)
            except OSError:
                pass
        side_err = _verify_and_cleanup_cli_side_effects(
            project_dir, before_lean_files, before_pkg_digests, expected_digests
        )
        if side_err:
            raise WorkspaceTamperError(side_err)
        if rc in {124, 127}:
            return False, current_proof, "CLI golf timed out/failed."
        if rc != 0:
            return False, current_proof, f"CLI golf exited rc={rc}."
        cand = _extract_lean_code_block(stdout_str)
        if not cand or not _is_strictly_shorter_proof(cand, current_proof):
            return False, current_proof, "CLI golf did not produce a shorter proof."
        ok, _ = _check_lean_snippet(
            project_dir,
            config,
            prior_declarations,
            cand,
            node.lean_name,
            head,
            timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
        )
        if ok:
            return True, cand, "Shortened by cli_agent proof golf"
        return False, current_proof, "CLI golf candidate failed verification."


class OpenAICompatBackend(ProverBackend):
    """Stdlib HTTP client for any OpenAI-compatible chat completions API with repair loop."""

    name = "openai_compat"

    def prove_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        api_key = os.environ.get(config.api_key_env, "").strip()
        if not config.api_base_url or not config.api_model or not api_key:
            return (
                False,
                "",
                f"Missing api_base_url, api_model, or env var {config.api_key_env}.",
            )
        parsed_url = urllib.parse.urlparse(config.api_base_url)
        if parsed_url.scheme not in {"http", "https"} or not parsed_url.netloc:
            return False, "", f"Invalid api_base_url scheme/host: {config.api_base_url!r}"

        project_dir = project_dir.resolve()
        head = _extract_signature_head(node.lean_spec)
        messages: list[dict[str, str]] = [
            {
                "role": "system",
                "content": (
                    "You are an expert Lean 4 theorem prover. Return ONLY a single ```lean``` "
                    "code block containing the exact requested theorem/lemma with a complete, "
                    "`sorry`-free proof using only standard Lean 4 axioms."
                ),
            },
            {
                "role": "user",
                "content": (
                    f"Prior proved context:\n```lean\n{chr(10).join(prior_declarations)}\n```\n\n"
                    f"Retrieved library hints:\n{_format_library_hints(node)}\n\n"
                    f"Informal proof hint:\n{node.latex_proof or '(none)'}\n\n"
                    f"Prove exactly:\n```lean\n{head} := by\n```"
                ),
            },
        ]

        last_diag = ""
        tokens_spent = 0
        url = config.api_base_url.rstrip("/") + "/chat/completions"

        for turn in range(1, config.max_repair_turns + 1):
            remaining_budget = max(512, config.max_tokens_per_node - tokens_spent)
            per_turn_max = min(remaining_budget, 4096)
            payload = json.dumps(
                {
                    "model": config.api_model,
                    "messages": messages,
                    "max_tokens": per_turn_max,
                }
            ).encode("utf-8")
            req = urllib.request.Request(
                url,
                data=payload,
                headers={
                    "Content-Type": "application/json",
                    "Authorization": f"Bearer {api_key}",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=120) as resp:
                    body = json.loads(resp.read().decode("utf-8"))
                choices = body.get("choices") if isinstance(body, dict) else None
                if not isinstance(choices, list) or not choices:
                    last_diag = "API response missing non-empty `choices`."
                    continue
                msg = choices[0].get("message") if isinstance(choices[0], dict) else None
                reply = (msg.get("content") or "").strip() if isinstance(msg, dict) else ""
                usage = body.get("usage") or {}
                tokens_spent += int(usage.get("total_tokens") or max(1, len(reply) // 4))
            except urllib.error.HTTPError as exc:
                last_diag = f"HTTP {exc.code}: {exc.reason}"
                if exc.code in {400, 401, 403, 404}:
                    return False, "", f"API request failed ({last_diag})"
                continue
            except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError, ValueError) as exc:
                last_diag = f"Transient API error: {exc}"
                continue

            messages.append({"role": "assistant", "content": reply})
            candidate = _extract_lean_code_block(reply)
            if not candidate:
                last_diag = "No ```lean``` block found in model output."
                if tokens_spent >= config.max_tokens_per_node:
                    break
                messages.append({"role": "user", "content": f"Error: {last_diag} Please retry."})
                continue

            ok, diag = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                candidate,
                expected_name=node.lean_name,
                expected_head=head,
                timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
            )
            if ok:
                return True, candidate, f"Solved by openai_compat ({config.api_model}) on turn {turn}"
            last_diag = diag
            if tokens_spent >= config.max_tokens_per_node:
                break
            messages.append(
                {
                    "role": "user",
                    "content": (
                        f"Lean 4 compiler error (turn {turn}):\n```\n"
                        f"{_extract_relevant_lean_diag(diag, 1500)}\n```\n"
                        "Fix the proof without altering the theorem signature or using `sorry`."
                    ),
                }
            )
        return (
            False,
            "",
            f"openai_compat exhausted {config.max_repair_turns} turns: "
            f"{_extract_relevant_lean_diag(last_diag, 400)}",
        )

    def golf_proof(
        self,
        node: PaperNode,
        dag: PaperDAG,
        project_dir: Path,
        prior_declarations: list[str],
        current_proof: str,
        linter_hints: str,
        config: PipelineConfig,
        expected_digests: dict[str, str] | None = None,
    ) -> tuple[bool, str, str]:
        api_key = os.environ.get(config.api_key_env, "").strip()
        if not config.api_base_url or not config.api_model or not api_key:
            return False, current_proof, "Missing API config for proof golf."
        parsed_url = urllib.parse.urlparse(config.api_base_url)
        if parsed_url.scheme not in {"http", "https"} or not parsed_url.netloc:
            return False, current_proof, "Invalid api_base_url."
        head = _extract_signature_head(node.lean_spec)
        url = config.api_base_url.rstrip("/") + "/chat/completions"
        payload = json.dumps(
            {
                "model": config.api_model,
                "messages": [
                    {
                        "role": "system",
                        "content": (
                            "You are an expert Lean 4 proof golfer. Return ONLY a single ```lean``` "
                            "block containing the EXACT same theorem signature with a strictly shorter, "
                            "idiomatic, sorry-free proof."
                        ),
                    },
                    {
                        "role": "user",
                        "content": (
                            f"Upstream proved declarations:\n```lean\n{chr(10).join(prior_declarations)}\n```\n\n"
                            f"Current working proof:\n```lean\n{current_proof}\n```\n"
                            + (f"\nLean linter hints:\n{linter_hints[:1000]}\n" if linter_hints else "")
                            + "\nShorten this proof without changing the signature."
                        ),
                    },
                ],
                "max_tokens": min(config.max_tokens_per_node, 2048),
            }
        ).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            headers={"Content-Type": "application/json", "Authorization": f"Bearer {api_key}"},
        )
        try:
            with urllib.request.urlopen(req, timeout=90) as resp:
                body = json.loads(resp.read().decode("utf-8"))
            choices = body.get("choices") if isinstance(body, dict) else None
            if not isinstance(choices, list) or not choices:
                return False, current_proof, "Golf API returned empty choices."
            msg = choices[0].get("message") if isinstance(choices[0], dict) else None
            reply = (msg.get("content") or "").strip() if isinstance(msg, dict) else ""
        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError, ValueError):
            return False, current_proof, "Golf API request failed."
        cand = _extract_lean_code_block(reply)
        if not cand or not _is_strictly_shorter_proof(cand, current_proof):
            return False, current_proof, "Golf API did not produce a shorter proof."
        ok, _ = _check_lean_snippet(
            project_dir,
            config,
            prior_declarations,
            cand,
            node.lean_name,
            head,
            timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
        )
        if ok:
            return True, cand, f"Shortened by openai_compat ({config.api_model}) proof golf"
        return False, current_proof, "Golf API candidate failed verification."


def build_backend(config: PipelineConfig) -> ProverBackend:
    if config.prover_backend == "cli_agent":
        return CLIAgentBackend()
    if config.prover_backend == "openai_compat":
        return OpenAICompatBackend()
    if config.prover_backend == "symbolic_only":
        return SymbolicOnlyBackend()
    raise ValueError(f"Unsupported prover backend: {config.prover_backend!r}")


def _ensure_defs_built(project_dir: Path, config: PipelineConfig) -> tuple[bool, str]:
    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return False, "require_sandbox=true but Linux `bwrap` is unavailable."
    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return False, "Unsafe workspace Lake config: " + "; ".join(cfg_errs[:4])
    try:
        (project_dir / ".lake").mkdir(exist_ok=True)
        targets = ["Specs.Defs"]
        if (project_dir / "Specs" / "Sanity.lean").exists():
            targets.append("Specs.Sanity")
        cmd = _maybe_sandbox_cmd(
            _lake_cmd(
                config,
                "build",
                *targets,
                forbidden_root=project_dir,
                allow_mock_fallback=(subprocess.run is not _ORIG_SUBPROCESS_RUN),
            ),
            project_dir,
            use_bwrap=(has_bwrap and config.require_sandbox),
            writable_local_deps=True,
        )
        uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        rc, stdout_str, stderr_str = _exec_subprocess(
            cmd,
            project_dir,
            timeout=(600 if uses_mathlib else 180),
        )
        combined = "\n".join(p for p in (stdout_str.strip(), stderr_str.strip()) if p)
        return rc == 0, combined
    except (subprocess.TimeoutExpired, OSError) as exc:
        return False, str(exc)


def _interactive_stdin_escalation(node: PaperNode, reason: str) -> str | None:
    print(f"\n[Interactive Tier-3 Escalation] Node `{node.id}` (`{node.lean_name}`) failed proving.")
    print(f"Reason: {reason}")
    print("Paste a complete Lean 4 theorem proof ending with an empty line, or press Enter to skip:")
    lines: list[str] = []
    try:
        while True:
            line = input()
            if not line.strip():
                break
            lines.append(line)
    except EOFError:
        return None
    joined = "\n".join(lines).strip()
    return joined or None


# --- Stage 5A & 5.5: Scoped Tier-0 Helpers & Proof Minimization / Golfing ---


def _proof_body_lines(proof_decl: str) -> list[str]:
    """Return non-empty lines of the proof body (after `:= by` or `:=`)."""
    head = split_declaration_head(proof_decl)
    tail = proof_decl[len(head) :].strip()
    if tail.startswith(":="):
        tail = tail[2:].strip()
    if tail.startswith("by"):
        rest = tail[2:]
        if not rest or rest[0].isspace():
            tail = rest.strip()
    return [ln for ln in tail.splitlines() if ln.strip()]


def _count_proof_body_lines(proof_decl: str) -> int:
    return len(_proof_body_lines(proof_decl))


def _is_strictly_shorter_proof(candidate: str, current: str) -> bool:
    cand_lines = _count_proof_body_lines(candidate)
    cur_lines = _count_proof_body_lines(current)
    return (cand_lines, len(candidate.strip())) < (cur_lines, len(current.strip()))


def _scoped_def_names(node: PaperNode, dag: PaperDAG, all_def_names: list[str]) -> list[str]:
    """Stage 5A: Restrict `simp only [...]` / `grind [...]` defs to those referenced by `node`."""
    if not all_def_names:
        return []
    spec_text = strip_lean_comments(node.lean_spec)
    dep_def_names: set[str] = set()
    # Collect transitive definition dependencies in the DAG
    seen: set[str] = set()
    stack = list(node.dependencies)
    while stack:
        d = stack.pop()
        if d in seen or d not in dag.nodes:
            continue
        seen.add(d)
        dn = dag.nodes[d]
        if dn.kind == NodeKind.DEFINITION and dn.lean_name:
            dep_def_names.add(dn.lean_name)
        stack.extend(dn.dependencies)

    scoped = [
        name
        for name in all_def_names
        if name in dep_def_names
        or bool(re.search(rf"(?<![\w']){re.escape(name)}(?![\w'])", spec_text))
    ]
    return scoped if scoped else all_def_names


def _probe_unused_tactic_lines(
    project_dir: Path,
    config: PipelineConfig,
    prior_declarations: list[str],
    proof_decl: str,
    timeout_s: int = 20,
) -> tuple[set[int], str]:
    """Run Lean 4's built-in `linter.unusedTactic` + `linter.unusedVariables` to spot dead lines.

    Returns `(0-based line indices inside proof_decl flagged by linter, raw warning summary)`.
    """
    project_dir = project_dir.resolve()
    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return set(), ""
    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return set(), "Unsafe workspace Lake config: " + "; ".join(cfg_errs[:4])
    extra_allowed = _resolve_extra_allowed_imports(project_dir, config)
    if audit_lean_source_text(
        proof_decl, "lint-probe", enforce_import_allowlist=True, extra_allowed_imports=extra_allowed
    ):
        return set(), "Proof failed static audit before linter probe."
    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)
    header_lines = [
        "import Specs.Defs",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "set_option linter.unusedTactic true",
        "set_option linter.unusedVariables true",
        "",
        *prior_declarations,
        "",
    ]
    header_text = "\n".join(header_lines)
    decl_start_line = header_text.count("\n") + 1  # 1-based line number of proof_decl[0]
    content = header_text + proof_decl + "\n"
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=probe_dir, prefix="_p2l_lint_", delete=False, encoding="utf-8"
    ) as tf:
        tf.write(content)
        tmp_path = Path(tf.name)
    try:
        uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        eff_timeout = max(timeout_s, 90) if uses_mathlib else timeout_s
        cmd, probe_env = _build_lean_probe_cmd_and_env(
            project_dir,
            config,
            tmp_path.relative_to(project_dir),
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        rc, stdout_str, stderr_str = _exec_subprocess(
            cmd, project_dir, timeout=eff_timeout, env=probe_env
        )
        if rc in {124, 127}:
            return set(), ""
        flagged: set[int] = set()
        hints: list[str] = []
        warn_re = re.compile(r":(\d+):\d+:\s*warning:(.+)")
        for ln in (stdout_str + "\n" + stderr_str).splitlines():
            m = warn_re.search(ln)
            if m:
                lineno = int(m.group(1))
                rel_idx = lineno - decl_start_line
                if rel_idx >= 0:
                    flagged.add(rel_idx)
                hints.append(ln.strip())
        return flagged, "\n".join(hints[:10])
    except (subprocess.TimeoutExpired, OSError):
        return set(), ""
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


_STRUCTURAL_TACTIC_PREFIXES: tuple[str, ...] = (
    "·",
    ". ",
    "| ",
    "case ",
    "rcases ",
    "cases ",
    "induction ",
    "refine ",
    "constructor",
    "intro ",
    "intros",
)


def minimize_lean_proof(
    project_dir: Path,
    config: PipelineConfig,
    prior_declarations: list[str],
    proof_decl: str,
    expected_name: str,
    expected_head: str,
    node_defs: list[str],
    backend: ProverBackend | None = None,
    node: PaperNode | None = None,
    dag: PaperDAG | None = None,
    expected_digests: dict[str, str] | None = None,
) -> tuple[str, int, int, str]:
    """Stage 5.5: Strictly monotonic, kernel-verified proof minimization (never regresses correctness).

    Returns `(best_proof_decl, lines_before, lines_after, note)`.
    """
    best = proof_decl.strip()
    lines_before = _count_proof_body_lines(best)
    if not config.enable_proof_minimization or lines_before <= 1:
        return best, lines_before, lines_before, ""

    notes: list[str] = []

    # 1. One-liner collapse check (single batched `lake lean` screen)
    collapse_cands: list[tuple[str, str, str]] = []
    for tactic in config.tier0_tactics:
        collapse_cands.append((tactic, f"{expected_head} := by\n  {tactic}", f"  {tactic}"))
        if node_defs and tactic == "grind":
            defs_csv = ", ".join(node_defs)
            collapse_cands.append(
                (tactic, f"{expected_head} := by\n  grind [{defs_csv}]", f"  grind [{defs_csv}]")
            )
    batch_idx, _ = _batch_screen_tier0(
        project_dir, config, prior_declarations, expected_head, expected_name, collapse_cands
    )
    if batch_idx:
        for idx in batch_idx:
            tactic, cand, _body = collapse_cands[idx]
            if _is_strictly_shorter_proof(cand, best):
                ok, _ = _check_lean_snippet(
                    project_dir,
                    config,
                    prior_declarations,
                    cand,
                    expected_name=expected_name,
                    expected_head=expected_head,
                    timeout_s=config.tier0_timeout_seconds,
                )
                if ok:
                    best = cand
                    lines_after = _count_proof_body_lines(best)
                    return (
                        best,
                        lines_before,
                        lines_after,
                        f"collapsed {lines_before}→{lines_after} line(s) via `{tactic}`",
                    )

    # 2. Lean `unusedTactic` / `unusedVariables` linter + bounded bottom-up line pruning
    decl_lines = best.splitlines()
    # Locate the `:= by` line so we only prune lines inside the tactic block
    by_line_idx = -1
    for i, ln in enumerate(decl_lines):
        if re.search(r":=\s*by\s*$", strip_lean_comments(ln)):
            by_line_idx = i
            break

    can_prune_lines = by_line_idx != -1 and len(decl_lines) - (by_line_idx + 1) >= 2
    will_run_llm_golf = (
        config.enable_llm_proof_golf
        and backend is not None
        and backend.name != "symbolic_only"
        and node is not None
        and dag is not None
        and _count_proof_body_lines(best) >= config.proof_golf_min_lines
    )
    flagged_lines: set[int] = set()
    linter_hints = ""
    if can_prune_lines or will_run_llm_golf:
        flagged_lines, linter_hints = _probe_unused_tactic_lines(
            project_dir, config, prior_declarations, best
        )

    if can_prune_lines:
        # Order candidate indices: linter-flagged lines first, then remaining non-structural lines bottom-up
        body_indices = list(range(by_line_idx + 1, len(decl_lines)))
        prioritized = [i for i in reversed(body_indices) if i in flagged_lines] + [
            i for i in reversed(body_indices) if i not in flagged_lines
        ]
        probes_used = 0
        uses_mathlib_m = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        max_probes = 4 if uses_mathlib_m else 10
        removed_count = 0
        # Track deleted original indices so every subsequent `orig_idx` maps accurately into `cur_lines_list`
        cur_lines_list = list(decl_lines)
        deleted_orig: set[int] = set()

        # Fast-path: if the linter flagged 2+ body lines, try deleting ALL of them in one probe first
        valid_flagged = [
            i for i in body_indices if i in flagged_lines and cur_lines_list[i].strip()
        ]
        if len(valid_flagged) >= 2 and len(cur_lines_list) - len(valid_flagged) > by_line_idx + 1:
            flagged_set = set(valid_flagged)
            batch_trial_lines = [
                ln for idx, ln in enumerate(cur_lines_list) if idx not in flagged_set
            ]
            batch_trial_decl = "\n".join(batch_trial_lines)
            probes_used += 1
            ok_batch, _ = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                batch_trial_decl,
                expected_name=expected_name,
                expected_head=expected_head,
                timeout_s=config.tier0_timeout_seconds,
            )
            if ok_batch:
                cur_lines_list = batch_trial_lines
                deleted_orig.update(flagged_set)
                best = batch_trial_decl
                removed_count += len(flagged_set)

        for orig_idx in prioritized:
            if probes_used >= max_probes:
                break
            if orig_idx in deleted_orig:
                continue
            cur_idx = orig_idx - sum(1 for d in deleted_orig if d < orig_idx)
            if cur_idx <= by_line_idx or cur_idx >= len(cur_lines_list):
                continue
            line_text = cur_lines_list[cur_idx]
            stripped_ln = line_text.strip()
            if not stripped_ln:
                continue
            if orig_idx not in flagged_lines:
                if any(stripped_ln.startswith(pref) for pref in _STRUCTURAL_TACTIC_PREFIXES):
                    continue
                # Skip lines that open a deeper indented block (e.g. `have h : ... := by`)
                cur_indent = len(line_text) - len(line_text.lstrip())
                if cur_idx + 1 < len(cur_lines_list):
                    nxt_ln = cur_lines_list[cur_idx + 1]
                    if nxt_ln.strip() and (len(nxt_ln) - len(nxt_ln.lstrip())) > cur_indent:
                        continue
            trial_lines = cur_lines_list[:cur_idx] + cur_lines_list[cur_idx + 1 :]
            if len(trial_lines) <= by_line_idx + 1:
                continue
            trial_decl = "\n".join(trial_lines)
            probes_used += 1
            ok, _ = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                trial_decl,
                expected_name=expected_name,
                expected_head=expected_head,
                timeout_s=config.tier0_timeout_seconds,
            )
            if ok:
                cur_lines_list = trial_lines
                deleted_orig.add(orig_idx)
                best = trial_decl
                removed_count += 1
        if removed_count > 0:
            notes.append(f"pruned {removed_count} redundant line(s)")

    # 3. Optional monotonic LLM proof-golfing pass for long proofs
    cur_body_lines = _count_proof_body_lines(best)
    if (
        config.enable_llm_proof_golf
        and backend is not None
        and backend.name != "symbolic_only"
        and node is not None
        and dag is not None
        and cur_body_lines >= config.proof_golf_min_lines
    ):
        improved, golfed, gnote = backend.golf_proof(
            node,
            dag,
            project_dir,
            prior_declarations,
            best,
            linter_hints,
            config,
            expected_digests=expected_digests,
        )
        if improved and _is_strictly_shorter_proof(golfed, best):
            best = golfed
            notes.append(gnote)

    lines_after = _count_proof_body_lines(best)
    summary = "; ".join(notes)
    if lines_after < lines_before and not summary:
        summary = f"shortened {lines_before}→{lines_after} lines"
    return best, lines_before, lines_after, summary


def detect_repeated_proof_blocks(dag: PaperDAG, min_lines: int = 3) -> list[str]:
    """Detect identical multi-line tactic blocks repeated across >= 2 proved theorems."""
    block_to_nodes: dict[tuple[str, ...], list[str]] = {}
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind in {NodeKind.ASSUMPTION, NodeKind.DEFINITION} or not node.lean_proof.strip():
            continue
        norm_lines = [
            re.sub(r"\s+", " ", strip_lean_comments(ln)).strip()
            for ln in _proof_body_lines(node.lean_proof)
        ]
        norm_lines = [ln for ln in norm_lines if ln]
        if len(norm_lines) < min_lines:
            continue
        seen_in_node: set[tuple[str, ...]] = set()
        for i in range(len(norm_lines) - min_lines + 1):
            window = tuple(norm_lines[i : i + min_lines])
            if window in seen_in_node:
                continue
            seen_in_node.add(window)
            block_to_nodes.setdefault(window, []).append(nid)

    warnings: list[str] = []
    reported_pairs: set[tuple[str, ...]] = set()
    for block, nids in block_to_nodes.items():
        if len(nids) >= 2:
            key = tuple(sorted(nids))
            if key not in reported_pairs:
                reported_pairs.add(key)
                msg = (
                    f"Stage 5.5 hint: repeated {min_lines}-line proof block shared by "
                    f"{list(key)} (starts with `{block[0][:60]}`) — consider extracting a private helper."
                )
                warnings.append(msg)
                dag.audit_log.append(msg)
    return warnings


def prove_dag(
    dag: PaperDAG,
    project_dir: Path,
    config: PipelineConfig,
    backend: ProverBackend | None = None,
    escalation_callback: Callable[[PaperNode, str], str | None] | None = None,
    expected_digests: dict[str, str] | None = None,
    on_node_updated: Callable[[PaperDAG], None] | None = None,
) -> dict[str, str]:
    """Run Tier-0 symbolic fast-path then Tier-2 pluggable backend in topological order."""
    project_dir = project_dir.resolve()
    active_backend = backend or build_backend(config)
    defs_ok, defs_err = _ensure_defs_built(project_dir, config)
    if not defs_ok:
        msg = f"Specs.Defs failed to build before proving: {defs_err[:600]}"
        dag.audit_log.append(msg)
        raise RuntimeError(msg)

    simp_def_names = [
        dag.nodes[d].lean_name
        for d in dag.topological_order
        if dag.nodes[d].kind == NodeKind.DEFINITION
        and is_valid_lean_ident(dag.nodes[d].lean_name)
        and is_definitional_decl(dag.nodes[d].lean_spec)
    ]

    prior_declarations: list[str] = []
    outcomes: dict[str, str] = {}

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind in {NodeKind.ASSUMPTION, NodeKind.DEFINITION}:
            continue
        if node.is_conjecture:
            outcomes[nid] = "SKIPPED (open conjecture — stated only per STANDARD.md)"
            dag.audit_log.append(
                f"Stage 5 skipped open conjecture `{nid}` (stated without attempting proof)."
            )
            continue

        head = _extract_signature_head(node.lean_spec)
        node_defs = _scoped_def_names(node, dag, simp_def_names)

        def _finalize_proved_node(
            raw_proof: str,
            tier_label: str,
            log_msg: str,
            outcome_prefix: str = "PROVED",
        ) -> None:
            final_proof, loc_before, loc_after, min_note = minimize_lean_proof(
                project_dir,
                config,
                prior_declarations,
                raw_proof,
                expected_name=node.lean_name,
                expected_head=head,
                node_defs=node_defs,
                backend=active_backend,
                node=node,
                dag=dag,
                expected_digests=expected_digests,
            )
            node.lean_proof = final_proof
            node.status = NodeStatus.PROVED
            node.proved_by_tier = tier_label
            node.escalation_reason = ""
            node.proof_lines_before_min = loc_before
            node.proof_lines_after_min = loc_after
            node.minimization_note = min_note
            prior_declarations.append(final_proof)
            outcomes[nid] = f"{outcome_prefix} ({tier_label})"
            if log_msg:
                dag.audit_log.append(log_msg)
            if min_note:
                dag.audit_log.append(
                    f"Stage 5.5 minimized `{nid}` ({loc_before}→{loc_after} lines): {min_note}"
                )
            if on_node_updated is not None:
                on_node_updated(dag)

        # Validate any existing / pre-supplied / resumed proof before spending Tier 0/2 compute
        prior_proof_diag = ""
        if node.lean_proof.strip():
            ok_existing, existing_diag = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                node.lean_proof.strip(),
                expected_name=node.lean_name,
                expected_head=head,
                timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
            )
            if ok_existing:
                tier = node.proved_by_tier or "provided"
                _finalize_proved_node(node.lean_proof.strip(), tier, "", outcome_prefix="RESUMED")
                continue
            # Preserve diagnostic in audit_log before clearing stale/invalid proof
            rel_existing = _extract_relevant_lean_diag(existing_diag, 240) if existing_diag else ""
            prior_proof_diag = rel_existing.splitlines()[0] if rel_existing else ""
            dag.audit_log.append(
                f"Warning: pre-supplied/resumed proof for `{nid}` failed verification and was cleared: "
                f"{prior_proof_diag or 'unknown error'}"
            )
            node.lean_proof = ""

        # Tier 0: Symbolic / Native Lean 4 fast-path (0 LLM cost)
        # Stage 5A: scope `node_defs` to definitions referenced by `node`, and prefer 1-liners first.
        proved = False
        tier0_candidates: list[tuple[str, str, str]] = []
        for tactic in config.tier0_tactics:
            tier0_candidates.append((tactic, f"{head} := by\n  {tactic}", f"  {tactic}"))
            if node_defs:
                defs_csv = ", ".join(node_defs)
                if tactic == "grind":
                    body_grind = f"  grind [{defs_csv}]"
                    tier0_candidates.append((tactic, f"{head} := by\n{body_grind}", body_grind))
                body_simp = f"  try simp only [{defs_csv}] at *\n  all_goals {tactic}"
                tier0_candidates.append((tactic, f"{head} := by\n{body_simp}", body_simp))

        batch_indices, tier0_diag = _batch_screen_tier0(
            project_dir, config, prior_declarations, head, node.lean_name, tier0_candidates
        )
        candidate_indices = (
            batch_indices if batch_indices is not None else list(range(len(tier0_candidates)))
        )

        for idx in candidate_indices:
            tactic, cand, _body = tier0_candidates[idx]
            ok, diag = _check_lean_snippet(
                project_dir,
                config,
                prior_declarations,
                cand,
                expected_name=node.lean_name,
                expected_head=head,
                timeout_s=config.tier0_timeout_seconds,
            )
            if ok:
                _finalize_proved_node(
                    cand, f"Tier0:{tactic}", f"Node {nid} proved by Tier0:{tactic}."
                )
                proved = True
                break
            if not tier0_diag and diag:
                rel_t0 = _extract_relevant_lean_diag(diag, 200)
                tier0_diag = rel_t0.splitlines()[0] if rel_t0 else ""

        if proved:
            continue

        # Tier 2: Pluggable frontier coding/reasoning agent
        ok, cand, note = active_backend.prove_node(
            node,
            dag,
            project_dir,
            prior_declarations,
            config,
            expected_digests=expected_digests,
        )
        if not ok and (tier0_diag or prior_proof_diag):
            diag_bits = []
            if prior_proof_diag:
                diag_bits.append(f"supplied proof: {prior_proof_diag}")
            if tier0_diag:
                diag_bits.append(f"Tier 0: {tier0_diag}")
            note = f"{note} ({'; '.join(diag_bits)})"
        if ok:
            _finalize_proved_node(
                cand,
                f"Tier2:{active_backend.name}",
                f"Node {nid} proved by Tier2:{active_backend.name}: {note}",
            )
            continue

        # Tier 3: Interactive escalation
        if config.mode == PipelineMode.INTERACTIVE:
            esc_fn = escalation_callback or _interactive_stdin_escalation
            human_proof = esc_fn(node, note)
            if human_proof:
                hok, hdiag = _check_lean_snippet(
                    project_dir,
                    config,
                    prior_declarations,
                    human_proof,
                    expected_name=node.lean_name,
                    expected_head=head,
                    timeout_s=(max(90, config.tier0_timeout_seconds * 2) if config.use_mathlib else 60),
                )
                if hok:
                    _finalize_proved_node(
                        human_proof,
                        "Tier3:human",
                        f"Node {nid} resolved via interactive Tier 3 escalation.",
                    )
                    continue
                note = f"Interactive escalation proof failed: {_extract_relevant_lean_diag(hdiag, 300)}"

        node.lean_proof = ""
        node.status = NodeStatus.ESCALATED
        node.escalation_reason = note
        outcomes[nid] = f"ESCALATED ({note})"
        dag.audit_log.append(f"Node {nid} ESCALATED (Tier 3): {note}")
        if on_node_updated is not None:
            on_node_updated(dag)

    detect_repeated_proof_blocks(dag)
    return outcomes
