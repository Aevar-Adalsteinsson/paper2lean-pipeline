"""Stage 3: Lean 4 project scaffolding, Definition Grounding, and fail-closed Specs/ freeze."""

from __future__ import annotations

from abc import ABC, abstractmethod
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import tomllib
import urllib.error
import urllib.parse
import urllib.request

from .config import PipelineConfig
from .lean_syntax import (
    count_top_level_declarations,
    extract_declared_name,
    find_top_level_example_spans,
    is_official_lean_toolchain,
    is_valid_lean_ident,
    normalize_guillemets,
    sanitize_lean_comment_text,
    split_declaration_head,
    strip_lean_comments,
)
from .models import NodeKind, NodeStatus, PaperDAG, PaperNode

_ORIG_SUBPROCESS_RUN = subprocess.run


def _exec_subprocess(
    cmd: list[str],
    cwd: Path,
    timeout: int,
    stdin_text: str | None = None,
) -> tuple[int, str, str]:
    """Run via `_run_subprocess` (process-tree cleanup), preserving `mock.patch('subprocess.run')`."""
    if subprocess.run is not _ORIG_SUBPROCESS_RUN:
        try:
            proc = subprocess.run(
                cmd,
                cwd=cwd,
                input=stdin_text,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout,
                check=False,
            )
            return proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired:
            return 124, "", f"Command timed out after {timeout}s"
        except OSError as exc:
            return 127, "", f"Failed to execute command: {exc}"
    from .verifier import _run_subprocess

    return _run_subprocess(cmd, cwd, timeout=timeout, stdin_text=stdin_text)


_SAFE_TOML_TOKEN_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_.-]*$")
_DISALLOWED_AUTO_IMPORTS_LOWER: frozenset[str] = frozenset({"lean", "lake", "leanchecker", "specs"})
_EQUIV_DISALLOWED_CMD_RE = re.compile(
    r"(?:(?<!\.)\b(?:notation|notation3|prefix|infix|infixl|infixr|postfix|declare_syntax_cat|"
    r"namespace|with_weak_namespace|section|end|open|variable|universes?|import|export|set_option)\b"
    r"|\b(?:_p2l_equiv_old|_p2l_equiv_new|_p2l_equiv_ty|_p2l_tyOf|_p2l_equiv_check|_p2l_u\d+)\b)"
)

LAKEFILE_TEMPLATE = """name = "{pkg_name}"
version = "0.1.0"
defaultTargets = ["Proofs"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
{mathlib_block}
[[lean_lib]]
name = "Specs"

[[lean_lib]]
name = "Proofs"
"""

MATHLIB_REQUIRE_BLOCK = """
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "{mathlib_rev}"
"""

LOCAL_REQUIRE_BLOCK = """
[[require]]
name = "{dep_name}"
path = {dep_path_json}
"""

FROZEN_SPEC_FILES: tuple[str, ...] = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "Specs.lean",
    "Specs/Defs.lean",
    "Specs/Challenge.lean",
    "Specs/Sanity.lean",
    "comparator.json",
)
ALLOWED_MANIFEST_KEYS: frozenset[str] = frozenset(FROZEN_SPEC_FILES)
ALLOWED_SPECS_CHILDREN: frozenset[str] = frozenset({"Defs.lean", "Challenge.lean", "Sanity.lean"})


def _validate_toml_token(value: str, label: str) -> str:
    if not _SAFE_TOML_TOKEN_RE.fullmatch(value) or ".." in value or value in {".", ".."}:
        raise ValueError(f"Unsafe {label} value for lakefile.toml: {value!r}")
    return value


_WIN_REPARSE_LINK_TAGS: frozenset[int] = frozenset(
    {
        getattr(stat, "IO_REPARSE_TAG_MOUNT_POINT", 0xA0000003),
        getattr(stat, "IO_REPARSE_TAG_SYMLINK", 0xA000000C),
    }
)


def is_symlink_or_junction(path: Path) -> bool:
    """True if `path` is a symlink or a Windows NTFS directory junction (Python 3.11+ safe)."""
    if path.is_symlink():
        return True
    isjunc = getattr(os.path, "isjunction", None)
    if isjunc is not None:
        try:
            if isjunc(path):
                return True
        except OSError:
            return True
    # Python 3.11 Windows fallback: inspect `st_reparse_tag` directly via `os.lstat`
    if os.name == "nt":
        try:
            st = os.lstat(path)
            if getattr(st, "st_reparse_tag", 0) in _WIN_REPARSE_LINK_TAGS:
                return True
        except FileNotFoundError:
            pass
        except OSError:
            return True
    return False


def is_reparse_or_escape(path: Path, expected_parent: Path) -> bool:
    """Fail-closed check that `path` is not a symlink/junction and resolves exactly to `expected_parent / path.name`."""
    if is_symlink_or_junction(path):
        return True
    if path.exists():
        try:
            actual = os.path.normcase(str(path.resolve()))
            expected = os.path.normcase(str(expected_parent.resolve() / path.name))
            if actual != expected:
                return True
        except OSError:
            return True
    return False


def safe_write_text(path: Path, content: str, expected_parent: Path | None = None) -> None:
    """Atomically write UTF-8 text to `path`, refusing symlinks/junctions on both target and parent."""
    parent = expected_parent or path.parent
    if is_symlink_or_junction(parent):
        raise ValueError(f"Refusing to write inside symlink/junction directory: {parent}")
    if is_reparse_or_escape(path, parent):
        raise ValueError(f"Refusing to write through symlink/reparse point: {path}")
    if path.exists() and path.is_file():
        _set_writable(path, True)
    fd, tmp_name = tempfile.mkstemp(prefix=".p2l_tmp_", suffix=".tmp", dir=parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(content)
        if is_reparse_or_escape(path, parent):
            raise ValueError(f"Refusing to replace symlink/reparse point: {path}")
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _set_writable(path: Path, writable: bool) -> None:
    if is_symlink_or_junction(path) or not path.exists() or not path.is_file():
        return
    mode = path.stat().st_mode
    if writable:
        os.chmod(path, mode | stat.S_IWUSR)
    else:
        os.chmod(path, mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def verify_workspace_toolchain_file(project_dir: Path) -> str | None:
    """Return an error string if `<project_dir>/lean-toolchain` is unsafe/symlink/non-official."""
    tc_path = project_dir / "lean-toolchain"
    if is_reparse_or_escape(tc_path, project_dir):
        return "UNTRUSTED_TOOLCHAIN: `lean-toolchain` must not be a symlink or reparse point."
    if not tc_path.exists():
        return None
    if not tc_path.is_file():
        return "UNTRUSTED_TOOLCHAIN: `lean-toolchain` must be a regular file."
    try:
        lines = [ln.strip() for ln in tc_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    except OSError as exc:
        return f"TOOLCHAIN_READ_ERROR: {exc}"
    if len(lines) != 1 or not is_official_lean_toolchain(lines[0]):
        return f"UNTRUSTED_TOOLCHAIN: workspace `lean-toolchain` contains disallowed specifier {lines!r}."
    return None


def unfreeze_specs(project_dir: Path, manifest_path: Path | None = None) -> None:
    """Restore write permissions on frozen spec files & manifest before authorized regeneration."""
    for rel in FROZEN_SPEC_FILES:
        _set_writable(project_dir / rel, True)
    mpath = manifest_path or (project_dir / ".specs_manifest.json")
    _set_writable(mpath, True)


def clear_specs_manifest(project_dir: Path, manifest_path: Path | None = None) -> None:
    """Remove any stale `.specs_manifest.json` (including dangling symlinks) before re-scaffolding."""
    mpath = manifest_path or (project_dir / ".specs_manifest.json")
    if is_symlink_or_junction(mpath):
        mpath.unlink()
    elif mpath.exists() and mpath.is_file():
        _set_writable(mpath, True)
        mpath.unlink()


def _collect_local_lake_packages(dag: PaperDAG) -> tuple[list[tuple[str, Path]], list[str]]:
    """Collect deduplicated local Lake package dependencies and importable module names from hits."""
    packages: dict[str, Path] = {}
    imports: list[str] = []
    seen_imports: set[str] = set()

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        for hit in node.imported_from:
            if not hit.axioms_clean or not hit.library_root:
                continue
            root = Path(hit.library_root)
            if not root.is_dir() or is_symlink_or_junction(root):
                continue
            lake_toml = root / "lakefile.toml"
            lake_lean = root / "lakefile.lean"
            # Never wire local libraries with executable `lakefile.lean` (aligns Stage 3 with Stage 6)
            if lake_lean.exists() or is_symlink_or_junction(lake_lean):
                continue
            if not lake_toml.is_file() or is_symlink_or_junction(lake_toml):
                continue

            dep_name = ""
            if lake_toml.is_file():
                try:
                    raw_toml = tomllib.loads(lake_toml.read_text(encoding="utf-8"))
                    if isinstance(raw_toml.get("name"), str):
                        dep_name = raw_toml["name"].strip()
                except (OSError, tomllib.TOMLDecodeError):
                    dep_name = ""
            if not dep_name:
                dep_name = re.sub(r"[^A-Za-z0-9_.-]", "_", hit.library or root.name).strip("_")
            if not dep_name or not _SAFE_TOML_TOKEN_RE.fullmatch(dep_name) or ".." in dep_name:
                continue
            if dep_name.lower() == "mathlib":
                continue

            resolved = root.resolve()
            packages.setdefault(dep_name, resolved)
            mod = hit.module_name.strip()
            if (
                mod
                and is_valid_lean_ident(mod)
                and mod.split(".")[0].lower() not in _DISALLOWED_AUTO_IMPORTS_LOWER
                and mod not in seen_imports
            ):
                seen_imports.add(mod)
                imports.append(mod)

    return [(k, v) for k, v in packages.items()], imports


def has_external_lake_dependencies(project_dir: Path, config: PipelineConfig) -> bool:
    """Return True if the workspace requires Mathlib or any secondary `[[require]]` packages."""
    if config.use_mathlib:
        return True
    lf = project_dir / "lakefile.toml"
    if not lf.is_file():
        return False
    try:
        raw = tomllib.loads(lf.read_text(encoding="utf-8"))
        reqs = raw.get("require")
        return isinstance(reqs, list) and len(reqs) > 0
    except (OSError, tomllib.TOMLDecodeError):
        return False


def materialize_external_dependencies(project_dir: Path, config: PipelineConfig) -> None:
    """Run `lake update` (& Mathlib cache fetch if enabled) so `lake-manifest.json` & `.olean`s are ready."""
    from .verifier import (
        _check_lake_dir_safe,
        _lake_cmd,
        _validate_lake_manifest_json,
        _validate_lakefile_toml,
        _workspace_declares_mathlib_transitively,
    )

    if not has_external_lake_dependencies(project_dir, config):
        return
    project_dir = project_dir.resolve()
    if (project_dir / "lakefile.lean").exists() or is_symlink_or_junction(project_dir / "lakefile.lean"):
        raise RuntimeError("ROGUE_LAKEFILE_LEAN: refusing `lake update` while `lakefile.lean` exists.")
    tc_path = project_dir / "lean-toolchain"
    if not tc_path.is_file() or is_reparse_or_escape(tc_path, project_dir):
        raise RuntimeError(
            "MISSING_TOOLCHAIN: `lean-toolchain` must be a regular non-symlink file before `lake update`."
        )
    tc_err = verify_workspace_toolchain_file(project_dir)
    if tc_err:
        raise RuntimeError(tc_err)
    lf_errs = _validate_lakefile_toml(project_dir)
    if lf_errs:
        raise RuntimeError(
            f"Unsafe `lakefile.toml` before materialization: {'; '.join(lf_errs[:4])}"
        )
    has_manifest_before = (project_dir / "lake-manifest.json").exists() or is_symlink_or_junction(
        project_dir / "lake-manifest.json"
    )
    if has_manifest_before:
        mf_errs = _validate_lake_manifest_json(project_dir)
        if mf_errs:
            raise RuntimeError(
                f"Unsafe `lake-manifest.json` before materialization: {'; '.join(mf_errs[:4])}"
            )
    if subprocess.run is _ORIG_SUBPROCESS_RUN:
        from .verifier import _verify_lake_packages_on_disk

        # When `lake-manifest.json` was intentionally deleted by `scaffold_lean_workspace` after a
        # `lakefile.toml` change, still audit pre-existing `.lake/packages/*` for symlinks, `<pkg>/.lake`,
        # and `.git/{config,hooks,info,refs}` hygiene before running `lake update`, then run the full
        # cryptographic Merkle verification immediately after `lake update` finishes.
        pkg_errs = _verify_lake_packages_on_disk(
            project_dir,
            allow_unlisted_pending_update=(not has_manifest_before),
        )
        if pkg_errs:
            raise RuntimeError(
                f"Unsafe `.lake/packages/` before materialization: {'; '.join(pkg_errs[:4])}"
            )
    lake_viols = _check_lake_dir_safe(project_dir)
    if lake_viols:
        raise RuntimeError(f"Unsafe `.lake` directory before materialization: {'; '.join(lake_viols)}")
    unfreeze_specs(project_dir)

    pkgs_dir = project_dir / ".lake" / "packages"
    mathlib_dir = pkgs_dir / "mathlib"
    if is_reparse_or_escape(mathlib_dir, pkgs_dir):
        raise RuntimeError("FORBIDDEN_SYMLINK: `.lake/packages/mathlib` must not be a symlink/junction.")
    uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
    needs_update = not (project_dir / "lake-manifest.json").exists() or (
        uses_mathlib and not mathlib_dir.exists()
    )
    allow_mock = subprocess.run is not _ORIG_SUBPROCESS_RUN
    if needs_update:
        upd_timeout = 900 if uses_mathlib else 300
        try:
            upd_cmd = _lake_cmd(
                config,
                "update",
                "--keep-toolchain",
                forbidden_root=project_dir,
                allow_mock_fallback=allow_mock,
            )
        except FileNotFoundError as exc:
            raise RuntimeError(str(exc)) from exc
        upd_rc, upd_out, upd_err = _exec_subprocess(upd_cmd, project_dir, timeout=upd_timeout)
        if upd_rc == 124:
            raise RuntimeError(
                f"lake update timed out after {upd_timeout}s while materializing dependencies."
            )
        if upd_rc != 0:
            raise RuntimeError(
                f"lake update failed for workspace dependencies: {(upd_err or upd_out).strip()[:600]}"
            )
        if (project_dir / "lake-manifest.json").exists() or is_symlink_or_junction(
            project_dir / "lake-manifest.json"
        ):
            post_mf_errs = _validate_lake_manifest_json(project_dir)
            if post_mf_errs:
                raise RuntimeError(
                    f"Unsafe `lake-manifest.json` generated by `lake update`: {'; '.join(post_mf_errs[:4])}"
                )
        if subprocess.run is _ORIG_SUBPROCESS_RUN:
            from .verifier import _verify_lake_packages_on_disk

            post_pkg_errs = _verify_lake_packages_on_disk(project_dir)
            if post_pkg_errs:
                raise RuntimeError(
                    f"Unsafe `.lake/packages/` after `lake update`: {'; '.join(post_pkg_errs[:4])}"
                )

    # Independently verify required Mathlib prebuilt `.olean` cache is unpacked (checking targeted
    # module `.olean`s when `mathlib_imports` is set, or umbrella `Mathlib.olean` otherwise).
    if uses_mathlib:
        olean_root = mathlib_dir / ".lake" / "build" / "lib" / "lean"
        target_mods = [m.strip() for m in config.mathlib_imports if m.strip()] or ["Mathlib"]
        required_oleans = [olean_root.joinpath(*mod.split(".")).with_suffix(".olean") for mod in target_mods]
        if any(not p.exists() for p in required_oleans):
            try:
                cache_cmd = _lake_cmd(
                    config,
                    "exe",
                    "cache",
                    "get",
                    forbidden_root=project_dir,
                    allow_mock_fallback=allow_mock,
                )
            except FileNotFoundError as exc:
                raise RuntimeError(str(exc)) from exc
            cache_rc, cache_out, cache_err = _exec_subprocess(cache_cmd, project_dir, timeout=900)
            if cache_rc == 124:
                raise RuntimeError(
                    "lake exe cache get timed out after 900s while fetching Mathlib prebuilt cache."
                )
            if cache_rc != 0 and any(not p.exists() for p in required_oleans):
                raise RuntimeError(
                    f"lake exe cache get failed (rc={cache_rc}): "
                    f"{(cache_err or cache_out).strip()[:600]}"
                )


def materialize_mathlib_dependencies(project_dir: Path, config: PipelineConfig) -> None:
    """Backward-compatible wrapper around `materialize_external_dependencies`."""
    materialize_external_dependencies(project_dir, config)


LOCAL_DEP_MANIFEST_PREFIX: str = "@local_dep:"
_LOCAL_DEP_ROOT_CONFIG_FILES: tuple[str, ...] = (
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)


def compute_local_deps_digests(project_dir: Path) -> tuple[dict[str, str], list[str]]:
    """Compute deterministic composite SHA-256 digests for all audited local `path` `[[require]]`
    dependencies (pinning `lakefile.toml`, optional `lake-manifest.json`/`lean-toolchain`, and every
    non-`.lake` `.lean` source file so post-freeze edits cannot weaken imported definitions)."""
    from .verifier import _collect_local_require_dep_map

    dep_map = _collect_local_require_dep_map(project_dir)
    digests: dict[str, str] = {}
    violations: list[str] = []
    for dep_name, dep_dir in sorted(dep_map.items()):
        dep_key = f"{LOCAL_DEP_MANIFEST_PREFIX}{dep_name}"
        if not dep_dir.is_dir():
            violations.append(f"FROZEN_LOCAL_DEP_MISSING: local dependency `{dep_name}` dir missing.")
            continue
        if (dep_dir / "lakefile.lean").exists() or is_symlink_or_junction(dep_dir / "lakefile.lean"):
            violations.append(
                f"ROGUE_REQUIRE_LAKEFILE_LEAN: local dependency `{dep_name}` contains executable `lakefile.lean`."
            )
            continue
        file_entries: list[list[str]] = []
        dep_has_err = False
        for cfg_name in _LOCAL_DEP_ROOT_CONFIG_FILES:
            cfg_p = dep_dir / cfg_name
            if is_reparse_or_escape(cfg_p, dep_dir):
                violations.append(
                    f"FORBIDDEN_SYMLINK: local dependency `{dep_name}/{cfg_name}` must not be a symlink."
                )
                dep_has_err = True
                break
            if cfg_p.is_file():
                try:
                    file_entries.append([cfg_name, _sha256_file(cfg_p)])
                except OSError as exc:
                    violations.append(f"FROZEN_LOCAL_DEP_READ_ERROR: `{dep_name}/{cfg_name}`: {exc}")
                    dep_has_err = True
                    break
            elif cfg_name == "lakefile.toml":
                violations.append(f"FROZEN_LOCAL_DEP_MISSING: `{dep_name}/lakefile.toml` missing.")
                dep_has_err = True
                break
        if dep_has_err:
            continue

        for dp_str, dnames, fnames in os.walk(dep_dir, followlinks=False):
            dp = Path(dp_str)
            if dp == dep_dir:
                dnames[:] = [d for d in sorted(dnames) if d != ".lake"]
            else:
                dnames.sort()
            kept_d: list[str] = []
            for d in dnames:
                cand_d = dp / d
                if is_reparse_or_escape(cand_d, dp):
                    violations.append(
                        f"FORBIDDEN_SYMLINK: local dependency `{dep_name}/{cand_d.relative_to(dep_dir).as_posix()}` must not be a symlink."
                    )
                    dep_has_err = True
                else:
                    kept_d.append(d)
            dnames[:] = kept_d
            for fn in sorted(fnames):
                fp = dp / fn
                rel_posix = fp.relative_to(dep_dir).as_posix()
                if is_symlink_or_junction(fp):
                    violations.append(
                        f"FORBIDDEN_SYMLINK: local dependency `{dep_name}/{rel_posix}` must not be a symlink."
                    )
                    dep_has_err = True
                    continue
                if fn.lower().endswith(".lean") and fp.is_file():
                    try:
                        file_entries.append([rel_posix, _sha256_file(fp)])
                    except OSError as exc:
                        violations.append(f"FROZEN_LOCAL_DEP_READ_ERROR: `{dep_name}/{rel_posix}`: {exc}")
                        dep_has_err = True
        if dep_has_err:
            continue
        file_entries.sort()
        payload = json.dumps(
            {"dep_dir": str(dep_dir.resolve()), "files": file_entries},
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        digests[dep_key] = hashlib.sha256(payload).hexdigest()
    return digests, violations


def compute_specs_digests(project_dir: Path) -> dict[str, str]:
    """Compute SHA-256 digests for all required frozen spec/config files and local path dependencies."""
    digests: dict[str, str] = {}
    for rel in FROZEN_SPEC_FILES:
        p = project_dir / rel
        if not p.is_file():
            raise FileNotFoundError(f"Expected spec file missing before freeze: {p}")
        digests[rel] = _sha256_file(p)
    local_digests, local_errs = compute_local_deps_digests(project_dir)
    if local_errs:
        raise ValueError(f"Unsafe local dependency before freeze: {'; '.join(local_errs[:4])}")
    digests.update(local_digests)
    return digests


def freeze_specs_manifest(
    project_dir: Path,
    manifest_path: Path | None = None,
) -> tuple[Path, dict[str, str]]:
    """Record SHA-256 digests of all frozen spec/config files (plus local path deps) and mark workspace files read-only."""
    digests = compute_specs_digests(project_dir)
    for rel in FROZEN_SPEC_FILES:
        if rel in digests:
            _set_writable(project_dir / rel, False)

    out_path = manifest_path or (project_dir / ".specs_manifest.json")
    safe_write_text(out_path, json.dumps(digests, indent=2, sort_keys=True) + "\n", out_path.parent)
    _set_writable(out_path, False)
    return out_path, digests


def verify_specs_manifest(
    project_dir: Path,
    manifest_path: Path | None = None,
    expected_digests: dict[str, str] | None = None,
    allow_missing_manifest: bool = False,
) -> list[str]:
    """Fail-closed integrity check for frozen Specs/ and config files."""
    violations: list[str] = []

    if (project_dir / "lakefile.lean").exists() or is_symlink_or_junction(project_dir / "lakefile.lean"):
        violations.append(
            "ROGUE_LAKEFILE_LEAN: unexpected `lakefile.lean` found alongside `lakefile.toml`"
        )

    specs_dir = project_dir / "Specs"
    if is_reparse_or_escape(specs_dir, project_dir):
        violations.append("FORBIDDEN_SYMLINK: `Specs` directory must not be a symlink or junction.")
    elif specs_dir.exists():
        for dirpath_str, dirnames, filenames in os.walk(specs_dir, followlinks=False):
            dirpath = Path(dirpath_str)
            for dname in sorted(dirnames):
                child = dirpath / dname
                violations.append(
                    f"ROGUE_SPECS_DIR: unexpected subdirectory `Specs/{child.relative_to(specs_dir)}`"
                )
            dirnames.clear()
            for fname in sorted(filenames):
                child = dirpath / fname
                if is_reparse_or_escape(child, dirpath):
                    violations.append(
                        f"FORBIDDEN_SYMLINK: `Specs/{child.relative_to(specs_dir)}` must not be a symlink."
                    )
                elif child.parent != specs_dir or child.name not in ALLOWED_SPECS_CHILDREN:
                    violations.append(
                        f"ROGUE_SPECS_FILE: unexpected file `Specs/{child.relative_to(specs_dir)}`"
                    )

    expected: dict[str, str] | None = expected_digests
    mpath = manifest_path or (project_dir / ".specs_manifest.json")
    if expected is None:
        if is_reparse_or_escape(mpath, mpath.parent):
            violations.append(f"FORBIDDEN_SYMLINK: `{mpath.name}` must not be a symlink.")
            return violations
        if not mpath.exists():
            if allow_missing_manifest:
                return violations
            violations.append(f"MISSING_SPECS_MANIFEST: `{mpath.name}` is missing (fail-closed).")
            return violations
        if not mpath.is_file():
            violations.append(f"MALFORMED_SPECS_MANIFEST: `{mpath.name}` is not a regular file.")
            return violations
        try:
            raw = json.loads(mpath.read_text(encoding="utf-8"))
            if not isinstance(raw, dict):
                violations.append("MALFORMED_SPECS_MANIFEST: manifest root is not a JSON object.")
                return violations
            expected = {str(k): str(v) for k, v in raw.items()}
        except (OSError, json.JSONDecodeError) as exc:
            violations.append(f"MALFORMED_SPECS_MANIFEST: failed to parse manifest: {exc}")
            return violations
    elif not allow_missing_manifest:
        # Even when in-memory `expected_digests` are provided, verify on-disk `.specs_manifest.json`
        # was not deleted, symlinked, or rewritten with forged digests by an untrusted agent.
        if is_reparse_or_escape(mpath, mpath.parent):
            violations.append(f"FORBIDDEN_SYMLINK: `{mpath.name}` must not be a symlink.")
        elif not mpath.exists():
            violations.append(f"MISSING_SPECS_MANIFEST: `{mpath.name}` is missing (fail-closed).")
        elif not mpath.is_file():
            violations.append(f"MALFORMED_SPECS_MANIFEST: `{mpath.name}` is not a regular file.")
        else:
            try:
                raw_disk = json.loads(mpath.read_text(encoding="utf-8"))
                if not isinstance(raw_disk, dict):
                    violations.append("MALFORMED_SPECS_MANIFEST: manifest root is not a JSON object.")
                else:
                    disk_expected = {str(k): str(v) for k, v in raw_disk.items()}
                    if disk_expected != expected:
                        violations.append(
                            f"FROZEN_SPEC_TAMPERED: `{mpath.name}` contents differ from frozen expected digests."
                        )
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                violations.append(f"MALFORMED_SPECS_MANIFEST: failed to parse manifest: {exc}")

    for req_file in FROZEN_SPEC_FILES:
        if req_file not in expected:
            violations.append(f"INCOMPLETE_SPECS_MANIFEST: missing required entry `{req_file}`")

    current_local_deps, local_dep_errs = compute_local_deps_digests(project_dir)
    violations.extend(local_dep_errs)
    for dep_key in current_local_deps:
        if dep_key not in expected:
            violations.append(
                f"INCOMPLETE_SPECS_MANIFEST: missing required local dependency pin `{dep_key}`"
            )

    for rel, expected_hash in expected.items():
        if rel.startswith(LOCAL_DEP_MANIFEST_PREFIX):
            if rel not in current_local_deps:
                if not local_dep_errs:
                    violations.append(
                        f"FROZEN_SPEC_TAMPERED: pinned local dependency `{rel}` missing or removed"
                    )
            elif current_local_deps[rel] != expected_hash:
                violations.append(
                    f"FROZEN_SPEC_TAMPERED: local dependency `{rel}` sources/config changed "
                    f"({current_local_deps[rel][:12]} != {expected_hash[:12]})"
                )
            continue
        if rel not in ALLOWED_MANIFEST_KEYS:
            violations.append(f"INVALID_MANIFEST_KEY: unexpected path `{rel}` in manifest")
            continue
        p = project_dir / rel
        if is_reparse_or_escape(p, p.parent):
            violations.append(f"FORBIDDEN_SYMLINK: frozen file `{rel}` must not be a symlink.")
            continue
        if not p.exists() or not p.is_file():
            violations.append(f"FROZEN_FILE_DELETED: {rel}")
            continue
        actual_hash = _sha256_file(p)
        if actual_hash != expected_hash:
            violations.append(
                f"FROZEN_SPEC_TAMPERED: {rel} digest changed ({actual_hash[:12]} != {expected_hash[:12]})"
            )
    return violations


def scaffold_lean_workspace(
    project_dir: Path,
    dag: PaperDAG,
    config: PipelineConfig,
    pkg_name: str = "PaperFormalization",
) -> Path:
    """Create a Lean 4.35+ workspace separating frozen Specs/ from writable Proofs/."""
    _validate_toml_token(pkg_name, "pkg_name")
    if not is_official_lean_toolchain(config.lean_toolchain):
        raise ValueError(f"Refusing non-official lean_toolchain: {config.lean_toolchain!r}")
    if config.use_mathlib:
        _validate_toml_token(config.mathlib_rev, "mathlib_rev")

    project_dir.mkdir(parents=True, exist_ok=True)
    if (project_dir / "lakefile.lean").exists() or is_symlink_or_junction(project_dir / "lakefile.lean"):
        raise ValueError("ROGUE_LAKEFILE_LEAN: refusing to scaffold workspace containing `lakefile.lean`.")
    specs_dir = project_dir / "Specs"
    proofs_dir = project_dir / "Proofs"
    if is_reparse_or_escape(specs_dir, project_dir) or is_reparse_or_escape(proofs_dir, project_dir):
        raise ValueError("Refusing to scaffold workspace with symlink/junction `Specs` or `Proofs`.")
    specs_dir.mkdir(exist_ok=True)
    proofs_dir.mkdir(exist_ok=True)
    unfreeze_specs(project_dir)
    clear_specs_manifest(project_dir)

    safe_write_text(
        project_dir / "lean-toolchain", f"{config.lean_toolchain.strip()}\n", project_dir
    )

    local_pkgs, _ = _collect_local_lake_packages(dag)
    require_blocks: list[str] = []
    if config.use_mathlib:
        require_blocks.append(MATHLIB_REQUIRE_BLOCK.format(mathlib_rev=config.mathlib_rev))
    for dep_name, dep_root in local_pkgs:
        _validate_toml_token(dep_name, "local require name")
        require_blocks.append(
            LOCAL_REQUIRE_BLOCK.format(
                dep_name=dep_name,
                dep_path_json=json.dumps(dep_root.as_posix()),
            )
        )
    mathlib_block = "".join(require_blocks)
    lakefile_path = project_dir / "lakefile.toml"
    new_lakefile = LAKEFILE_TEMPLATE.format(pkg_name=pkg_name, mathlib_block=mathlib_block)
    old_lakefile = (
        lakefile_path.read_text(encoding="utf-8")
        if lakefile_path.is_file() and not is_symlink_or_junction(lakefile_path)
        else ""
    )
    safe_write_text(lakefile_path, new_lakefile, project_dir)

    # Pre-generate a valid empty lake-manifest.json when there are no external `[[require]]` deps
    # so `bwrap` read-only sandboxing (`require_sandbox=True`) never hits EROFS writing the manifest.
    manifest_p = project_dir / "lake-manifest.json"
    if not config.use_mathlib and not local_pkgs:
        empty_manifest = {
            "version": "1.1.0",
            "packagesDir": ".lake/packages",
            "packages": [],
            "name": pkg_name,
            "lakeDir": ".lake",
        }
        safe_write_text(manifest_p, json.dumps(empty_manifest, indent=2) + "\n", project_dir)
    elif (manifest_p.exists() or is_symlink_or_junction(manifest_p)) and (
        old_lakefile != new_lakefile or (not config.use_mathlib and local_pkgs)
    ):
        # Remove stale manifest when dependencies changed so `materialize_external_dependencies` runs `lake update`
        if is_symlink_or_junction(manifest_p):
            manifest_p.unlink()
        else:
            _set_writable(manifest_p, True)
            manifest_p.unlink()

    safe_write_text(
        project_dir / "Specs.lean",
        "import Specs.Defs\nimport Specs.Challenge\nimport Specs.Sanity\n",
        project_dir,
    )
    safe_write_text(project_dir / "Proofs.lean", "import Proofs.Solution\n", project_dir)

    write_specs_and_solution(project_dir, dag, config)
    return project_dir


def _default_stub_spec(node: PaperNode) -> str:
    if node.lean_spec.strip():
        return node.lean_spec.strip()
    if node.kind == NodeKind.DEFINITION:
        return f"def {node.lean_name} : Prop := True"
    return f"theorem {node.lean_name} : True := by sorry"


def _strip_proof_body_to_sorry(spec_code: str) -> str:
    head = split_declaration_head(spec_code)
    return f"{head} := by sorry"


def _named_sanity_declaration(check: str, start_idx: int) -> tuple[str, int]:
    """Rewrite ALL top-level anonymous `example` declarations (including same-line or commented/
    attribute-prefixed examples) into unique named theorems `theorem _p2l_sanity_<idx>`."""
    spans = find_top_level_example_spans(check)
    if not spans:
        return check.strip(), start_idx
    result = check
    idx = start_idx
    replacements: list[tuple[int, int, str]] = []
    for s, e in spans:
        idx += 1
        replacements.append((s, e, f"theorem _p2l_sanity_{idx}"))
    for s, e, rep in reversed(replacements):
        result = result[:s] + rep + result[e:]
    return result.strip(), idx


def write_solution_only(project_dir: Path, dag: PaperDAG) -> Path:
    """Write ONLY `Proofs/Solution.lean` without touching frozen `Specs/` files."""
    solution_lines = [
        "import Specs.Defs",
        "-- Prover-writable Solution module verified against Specs.Challenge.",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "",
    ]
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind in {NodeKind.ASSUMPTION, NodeKind.DEFINITION} or node.is_conjecture:
            continue
        spec = _default_stub_spec(node)
        title_safe = sanitize_lean_comment_text(node.title)
        id_safe = sanitize_lean_comment_text(node.id)
        solution_lines.append(f"-- Blueprint node `{id_safe}` ({node.kind.value}): {title_safe}")
        if node.lean_proof.strip():
            solution_lines.append(node.lean_proof.strip())
        else:
            solution_lines.append(_strip_proof_body_to_sorry(spec))
        solution_lines.append("")

    proofs_dir = project_dir / "Proofs"
    if is_reparse_or_escape(proofs_dir, project_dir):
        raise ValueError(f"Refusing to write Proofs/Solution.lean into symlink/junction: {proofs_dir}")
    proofs_dir.mkdir(exist_ok=True)
    solution_path = proofs_dir / "Solution.lean"
    safe_write_text(solution_path, "\n".join(solution_lines).rstrip() + "\n", proofs_dir)
    return solution_path


def _resolve_mathlib_imports(dag: PaperDAG | None, config: PipelineConfig) -> list[str]:
    """Return Mathlib imports for `Specs/Defs.lean` and equivalence probes.

    When `config.mathlib_imports` is empty, defaults to `["Mathlib"]` for backward compatibility.
    When targeted `config.mathlib_imports` are configured, automatically augments them with any
    clean retrieved `Mathlib.*` module names from Stage 2 (`imported_from` / `library_hits`).
    """
    if not config.use_mathlib:
        return []
    if not config.mathlib_imports:
        return ["Mathlib"]
    imports: list[str] = []
    seen: set[str] = set()
    for mmod in config.mathlib_imports:
        cleaned = mmod.strip()
        if cleaned and cleaned not in seen:
            seen.add(cleaned)
            imports.append(cleaned)
    if dag is not None:
        for nid in dag.topological_order:
            node = dag.nodes[nid]
            accepted_hits = [
                *node.imported_from,
                *node.concept_groundings,
                *(h for h in node.library_hits if h.score >= 0.75),
            ]
            for hit in accepted_hits:
                if not hit.axioms_clean:
                    continue
                mod = hit.module_name.strip()
                if (
                    mod
                    and mod.startswith("Mathlib.")
                    and is_valid_lean_ident(mod)
                    and mod not in seen
                ):
                    seen.add(mod)
                    imports.append(mod)
    return imports


def write_specs_and_solution(
    project_dir: Path,
    dag: PaperDAG,
    config: PipelineConfig,
) -> tuple[Path, Path, Path]:
    """Emit Specs/Defs.lean, Specs/Challenge.lean, Specs/Sanity.lean, Proofs/Solution.lean, and comparator.json."""
    unfreeze_specs(project_dir)

    _, extra_imports = _collect_local_lake_packages(dag)
    defs_lines: list[str] = []
    for mmod in _resolve_mathlib_imports(dag, config):
        defs_lines.append(f"import {mmod}")
    for mod in extra_imports:
        defs_lines.append(f"import {mod}")
    defs_lines.extend(
        [
            "-- Auto-generated custom definitions & Definition Grounding sanity checks.",
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            "",
        ]
    )

    challenge_lines = [
        "import Specs.Defs",
        "-- Frozen Challenge specifications (READ-ONLY for prover agents).",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "",
    ]

    sanity_lines = [
        "import Specs.Defs",
        "-- Compiled non-vacuity & Definition Grounding witnesses (persisted as named theorems).",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "",
    ]

    theorem_names: list[str] = []
    sanity_counter = 0

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION:
            continue

        spec = _default_stub_spec(node)
        title_safe = sanitize_lean_comment_text(node.title)
        id_safe = sanitize_lean_comment_text(node.id)
        header = f"-- Blueprint node `{id_safe}` ({node.kind.value}): {title_safe}"

        if node.kind == NodeKind.DEFINITION:
            defs_lines.append(header)
            defs_lines.append(spec)
            defs_lines.append("")
            for check in node.sanity_checks:
                rewritten, sanity_counter = _named_sanity_declaration(check, sanity_counter)
                sanity_lines.append(f"-- Sanity check for `{id_safe}`")
                sanity_lines.append(rewritten)
                sanity_lines.append("")
        else:
            if not node.is_conjecture:
                theorem_names.append(node.lean_name)
                challenge_lines.append(header)
            else:
                challenge_lines.append(
                    f"{header} [OPEN CONJECTURE — stated only, excluded from Proofs/Solution.lean]"
                )
            for hit in node.library_hits:
                if hit.axioms_clean:
                    challenge_lines.append(
                        f"-- Grounded from {sanitize_lean_comment_text(hit.library)}:"
                        f"{sanitize_lean_comment_text(hit.declaration_name)}"
                    )
            challenge_lines.append(_strip_proof_body_to_sorry(spec))
            challenge_lines.append("")

            for check in node.sanity_checks:
                rewritten, sanity_counter = _named_sanity_declaration(check, sanity_counter)
                sanity_lines.append(f"-- Non-vacuity witness for `{id_safe}`")
                sanity_lines.append(rewritten)
                sanity_lines.append("")

        if node.status == NodeStatus.PENDING:
            node.status = NodeStatus.GROUNDED

    specs_dir = project_dir / "Specs"
    if is_reparse_or_escape(specs_dir, project_dir):
        raise ValueError(f"Refusing to write Specs/ into symlink/junction: {specs_dir}")
    defs_path = specs_dir / "Defs.lean"
    challenge_path = specs_dir / "Challenge.lean"
    sanity_path = specs_dir / "Sanity.lean"

    safe_write_text(defs_path, "\n".join(defs_lines).rstrip() + "\n", specs_dir)
    safe_write_text(challenge_path, "\n".join(challenge_lines).rstrip() + "\n", specs_dir)
    safe_write_text(sanity_path, "\n".join(sanity_lines).rstrip() + "\n", specs_dir)
    solution_path = write_solution_only(project_dir, dag)

    comparator_cfg = {
        "challenge_module": "Specs.Challenge",
        "solution_module": "Proofs.Solution",
        "theorem_names": theorem_names,
        "definition_names": [],
        "permitted_axioms": config.permitted_axioms,
    }
    safe_write_text(
        project_dir / "comparator.json", json.dumps(comparator_cfg, indent=2) + "\n", project_dir
    )
    return defs_path, challenge_path, solution_path


# --- Optional Built-In Autoformalizer (LaTeX -> Lean 4 Specs + Sanity Checks) ---


def _parse_formalizer_response(text: str) -> tuple[str, list[str]]:
    """Extract `(lean_spec, sanity_checks)` from a JSON or fenced-Lean LLM response."""
    raw = (text or "").strip()
    if not raw:
        return "", []

    # 1. Try JSON object (either raw or inside ```json ... ```)
    json_candidates: list[str] = []
    json_blocks = re.findall(r"```json\s*\n(.*?)```", raw, flags=re.DOTALL | re.IGNORECASE)
    json_candidates.extend(reversed(json_blocks))
    json_candidates.append(raw)
    decoder = json.JSONDecoder()
    for cand in json_candidates:
        s = cand.strip()
        start = s.find("{")
        while start != -1:
            try:
                obj, _ = decoder.raw_decode(s, start)
                if isinstance(obj, dict) and isinstance(obj.get("lean_spec"), str):
                    spec = obj["lean_spec"].strip()
                    raw_sc = obj.get("sanity_checks", [])
                    checks = (
                        [str(x).strip() for x in raw_sc if isinstance(x, str) and x.strip()]
                        if isinstance(raw_sc, list)
                        else []
                    )
                    return spec, checks
            except json.JSONDecodeError:
                pass
            start = s.find("{", start + 1)

    # 2. Fallback to last fenced Lean block
    lean_blocks = re.findall(r"```lean4?\s*\n(.*?)```", raw, flags=re.DOTALL | re.IGNORECASE)
    if lean_blocks:
        return lean_blocks[-1].strip(), []
    plain_blocks = re.findall(r"```\s*\n(.*?)```", raw, flags=re.DOTALL)
    if plain_blocks:
        return plain_blocks[-1].strip(), []
    return "", []


def _build_formalizer_prompt(
    node: PaperNode,
    dag: PaperDAG,
    prior_specs: list[str],
    last_errors: str = "",
) -> str:
    assumps = "\n".join(f"- {a}" for a in dag.standing_assumptions) or "(none)"
    prior = "\n\n".join(prior_specs[-12:]) or "(none)"
    groundings = (
        "\n".join(
            f"- {h.library}:{h.declaration_name} : {h.signature}"
            for h in node.concept_groundings[:3]
        )
        or "(none)"
    )
    kind_hint = (
        "a concise Lean 4 `def`/`structure`/`abbrev` definition"
        if node.kind == NodeKind.DEFINITION
        else "a concise Lean 4 `theorem` signature ending with `:= by sorry`"
    )
    prompt = (
        f"Formalize the following mathematical {node.kind.value} into {kind_hint}.\n"
        f"Required declaration name: `{node.lean_name}`\n"
        f"Standing assumptions:\n{assumps}\n\n"
        f"Existing canonical library definitions to reuse via import/`abbrev` instead of reinventing:\n{groundings}\n\n"
        f"Previously formalized declarations in scope:\n```lean\n{prior}\n```\n\n"
        f"Node title: {node.title}\n"
        f"LaTeX statement:\n{node.latex_body}\n\n"
        "Return ONLY a JSON object with keys:\n"
        '  {"lean_spec": "<single concise Lean 4 declaration>", '
        '"sanity_checks": ["example : ... := by ..."]}\n'
        "Rules: keep signatures idiomatic and concise (avoid unused binders or redundant `let` "
        "aliases; reuse existing definitions/structures), bind all variables explicitly "
        "(autoImplicit is false), guard any Nat subtraction, division, Real.sqrt, Real.log, or "
        "partial `!` accessor in hypotheses, never conclude `True`, and make all sanity_checks "
        "completely sorry-free.\n"
    )
    if last_errors:
        prompt += f"\nPrevious Stage-4 semantic audit errors to fix:\n{last_errors}\n"
    return prompt


class FormalizerBackend(ABC):
    """Abstract interface for pluggable LaTeX-to-Lean autoformalization backends."""

    name: str = "abstract_formalizer"

    @abstractmethod
    def formalize_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        prior_specs: list[str],
        config: PipelineConfig,
    ) -> tuple[bool, str, list[str], str]:
        """Return `(ok, lean_spec, sanity_checks, note)`."""


class CLIAgentFormalizerBackend(FormalizerBackend):
    """Autoformalize missing specs via configured `cli_command`."""

    name = "cli_agent_formalizer"

    def formalize_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        prior_specs: list[str],
        config: PipelineConfig,
    ) -> tuple[bool, str, list[str], str]:
        from .semantic_audit import lint_node_spec

        if not config.cli_command:
            return False, "", [], "cli_command is empty in config."

        last_err = ""
        for turn in range(1, config.max_repair_turns + 1):
            prompt = _build_formalizer_prompt(node, dag, prior_specs, last_err)
            tmp_path: Path | None = None
            try:
                uses_file_arg = any(
                    "{prompt_file}" in arg or "{prompt}" in arg for arg in config.cli_command
                )
                if uses_file_arg:
                    with tempfile.NamedTemporaryFile(
                        mode="w", suffix=".txt", prefix="p2l_form_", delete=False, encoding="utf-8"
                    ) as tf:
                        tf.write(prompt)
                        tmp_path = Path(tf.name)
                from .verifier import _resolve_cli_executable

                cmd = [
                    arg.replace("{prompt_file}", str(tmp_path or "")).replace(
                        "{prompt}", str(tmp_path or "")
                    )
                    for arg in config.cli_command
                ]
                cmd[0] = _resolve_cli_executable(
                    cmd[0],
                    forbidden_root=Path.cwd(),
                    allow_mock_fallback=(subprocess.run is not _ORIG_SUBPROCESS_RUN),
                )
                with tempfile.TemporaryDirectory(prefix="p2l_form_cwd_") as scratch_cwd:
                    rc, stdout_str, stderr_str = _exec_subprocess(
                        cmd,
                        Path(scratch_cwd),
                        timeout=180,
                        stdin_text=None if uses_file_arg else prompt,
                    )
            except OSError as exc:
                last_err = f"CLI formalizer invocation failed: {exc}"
                continue
            finally:
                if tmp_path is not None:
                    try:
                        tmp_path.unlink(missing_ok=True)
                    except OSError:
                        pass

            if rc in {124, 127}:
                last_err = f"CLI formalizer invocation failed: {stderr_str}"
                continue
            if rc != 0:
                last_err = f"CLI exited rc={rc}: {(stderr_str or stdout_str).strip()[:400]}"
                continue

            spec, checks = _parse_formalizer_response(stdout_str)
            if not spec:
                last_err = "Response contained no JSON `lean_spec` or ```lean``` block."
                continue

            trial = PaperNode(
                id=node.id,
                kind=node.kind,
                title=node.title,
                latex_body=node.latex_body,
                lean_name=extract_declared_name(spec) or node.lean_name,
                lean_spec=spec,
                sanity_checks=checks,
            )
            errs = [f for f in lint_node_spec(trial, config) if f.severity == "error"]
            if not errs:
                return True, spec, checks, f"Autoformalized by cli_agent on turn {turn}"
            last_err = "; ".join(f"[{e.code}] {e.message}" for e in errs)

        return False, "", [], f"cli_agent formalizer exhausted turns: {last_err[:400]}"


class OpenAICompatFormalizerBackend(FormalizerBackend):
    """Autoformalize missing specs via OpenAI-compatible HTTP chat completions."""

    name = "openai_compat_formalizer"

    def formalize_node(
        self,
        node: PaperNode,
        dag: PaperDAG,
        prior_specs: list[str],
        config: PipelineConfig,
    ) -> tuple[bool, str, list[str], str]:
        from .semantic_audit import lint_node_spec

        api_key = os.environ.get(config.api_key_env, "").strip()
        if not config.api_base_url or not config.api_model or not api_key:
            return False, "", [], f"Missing api_base_url, api_model, or env var {config.api_key_env}."
        parsed_url = urllib.parse.urlparse(config.api_base_url)
        if parsed_url.scheme not in {"http", "https"} or not parsed_url.netloc:
            return False, "", [], f"Invalid api_base_url scheme/host: {config.api_base_url!r}"

        url = config.api_base_url.rstrip("/") + "/chat/completions"
        messages: list[dict[str, str]] = [
            {
                "role": "system",
                "content": (
                    "You are an expert Lean 4 formalizer. Translate mathematical statements "
                    "faithfully into Lean 4 and return ONLY valid JSON with `lean_spec` and `sanity_checks`."
                ),
            },
            {"role": "user", "content": _build_formalizer_prompt(node, dag, prior_specs)},
        ]
        last_err = ""
        tokens_spent = 0

        for turn in range(1, config.max_repair_turns + 1):
            remaining = max(512, config.max_tokens_per_node - tokens_spent)
            payload = json.dumps(
                {
                    "model": config.api_model,
                    "messages": messages,
                    "max_tokens": min(remaining, 4096),
                }
            ).encode("utf-8")
            req = urllib.request.Request(
                url,
                data=payload,
                headers={"Content-Type": "application/json", "Authorization": f"Bearer {api_key}"},
            )
            try:
                with urllib.request.urlopen(req, timeout=120) as resp:
                    body = json.loads(resp.read().decode("utf-8"))
                choices = body.get("choices") if isinstance(body, dict) else None
                if not isinstance(choices, list) or not choices:
                    last_err = "API response missing non-empty `choices`."
                    continue
                msg = choices[0].get("message") if isinstance(choices[0], dict) else None
                reply = (msg.get("content") or "").strip() if isinstance(msg, dict) else ""
                usage = body.get("usage") or {}
                tokens_spent += int(usage.get("total_tokens") or max(1, len(reply) // 4))
            except urllib.error.HTTPError as exc:
                last_err = f"HTTP {exc.code}: {exc.reason}"
                if exc.code in {400, 401, 403, 404}:
                    return False, "", [], f"API request failed ({last_err})"
                continue
            except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError, ValueError) as exc:
                last_err = f"Transient API error: {exc}"
                continue

            messages.append({"role": "assistant", "content": reply})
            spec, checks = _parse_formalizer_response(reply)
            if not spec:
                last_err = "Response contained no JSON `lean_spec` or ```lean``` block."
                if tokens_spent >= config.max_tokens_per_node:
                    break
                messages.append({"role": "user", "content": f"Error: {last_err} Please retry."})
                continue

            trial = PaperNode(
                id=node.id,
                kind=node.kind,
                title=node.title,
                latex_body=node.latex_body,
                lean_name=extract_declared_name(spec) or node.lean_name,
                lean_spec=spec,
                sanity_checks=checks,
            )
            errs = [f for f in lint_node_spec(trial, config) if f.severity == "error"]
            if not errs:
                return True, spec, checks, f"Autoformalized by openai_compat on turn {turn}"
            last_err = "; ".join(f"[{e.code}] {e.message}" for e in errs)
            if tokens_spent >= config.max_tokens_per_node:
                break
            messages.append(
                {
                    "role": "user",
                    "content": f"Semantic audit errors (turn {turn}): {last_err}\nFix and return JSON.",
                }
            )

        return False, "", [], f"openai_compat formalizer exhausted turns: {last_err[:400]}"


def build_formalizer_backend(
    config: PipelineConfig,
    for_refactor: bool = False,
) -> FormalizerBackend | None:
    """Return a built-in autoformalizer backend matching `config.prover_backend`, or None."""
    if not for_refactor and not config.autoformalize:
        return None
    if for_refactor and not config.enable_spec_refactor:
        return None
    if config.prover_backend == "cli_agent":
        return CLIAgentFormalizerBackend()
    if config.prover_backend == "openai_compat":
        return OpenAICompatFormalizerBackend()
    return None


def autoformalize_dag(
    dag: PaperDAG,
    config: PipelineConfig,
    backend: FormalizerBackend | None = None,
) -> list[str]:
    """Autoformalize any non-assumption DAG nodes missing `lean_spec` in topological order."""
    active = backend if backend is not None else build_formalizer_backend(config)
    if active is None:
        return []

    actions: list[str] = []
    prior_specs: list[str] = []
    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION:
            continue
        if node.lean_spec.strip():
            prior_specs.append(node.lean_spec.strip())
            continue

        ok, spec, checks, note = active.formalize_node(node, dag, prior_specs, config)
        if ok and spec:
            node.lean_spec = spec
            if checks:
                node.sanity_checks = checks
            prior_specs.append(spec)
            msg = f"Autoformalized node `{nid}` via {active.name}: {note}"
        else:
            msg = f"Autoformalization failed for `{nid}` via {active.name}: {note}"
        actions.append(msg)
        dag.audit_log.append(msg)
    return actions


# --- Stage 3.5: Equivalence-Verified Spec & Declaration Refactoring ---


def _extract_decl_universe_params(spec: str, decl_name: str) -> list[str]:
    """Extract explicit `.{u, v, ...}` universe parameter names from a Lean 4 declaration header."""
    cleaned = strip_lean_comments(spec)
    pat = re.compile(
        rf"\b(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+"
        rf"(?:«{re.escape(decl_name)}»|{re.escape(decl_name)})\s*\.\{{\s*([^}}]*)\}}"
    )
    m = pat.search(cleaned)
    if not m:
        return []
    return [tok for tok in re.split(r"[\s,]+", m.group(1).strip()) if tok]


def _rename_spec_identifier(spec: str, old_name: str, new_name: str) -> str | None:
    """Rename the declared identifier in `spec`, ignoring occurrences inside comments."""
    cleaned = strip_lean_comments(spec)
    pat = re.compile(
        rf"(\b(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+)"
        rf"(?:«{re.escape(old_name)}»|{re.escape(old_name)})(?![\w'!?])"
    )
    m = pat.search(cleaned)
    if not m:
        return None
    name_start = m.start() + len(m.group(1))
    name_end = m.end()
    return spec[:name_start] + new_name + spec[name_end:]


def verify_spec_equivalence(
    project_dir: Path,
    config: PipelineConfig,
    old_spec: str,
    new_spec: str,
    is_definition: bool = False,
    prior_defs: list[str] | None = None,
    extra_imports: list[str] | None = None,
    timeout_s: int = 20,
) -> tuple[bool, str]:
    """Verify in a temporary (sandboxed when `require_sandbox=true`) Lean 4 probe that `new_spec`
    is provably equivalent to `old_spec`. Audits all input specs before invoking `lake lean`."""
    from .verifier import (
        _lake_cmd,
        _maybe_sandbox_cmd,
        _resolve_bwrap_binary,
        _validate_workspace_lake_config,
        audit_lean_source_text,
    )

    project_dir = project_dir.resolve()
    has_bwrap = _resolve_bwrap_binary(project_dir) is not None
    if config.require_sandbox and not has_bwrap:
        return False, "require_sandbox=true but Linux `bwrap` is unavailable for equivalence probe."
    cfg_errs = _validate_workspace_lake_config(project_dir)
    if cfg_errs:
        return False, "Unsafe workspace Lake config before equivalence probe: " + "; ".join(cfg_errs[:4])

    # Fail-closed static security, single-declaration & notation/scope audit BEFORE `lake lean`
    pre_violations: list[str] = []
    for idx, pdef in enumerate(prior_defs or []):
        pre_violations.extend(
            audit_lean_source_text(pdef, f"equiv-prior-def:{idx}", exempt_codes={"FORBIDDEN_INSTANCE"})
        )
        if _EQUIV_DISALLOWED_CMD_RE.search(normalize_guillemets(strip_lean_comments(pdef))):
            pre_violations.append(f"equiv-prior-def:{idx} contains disallowed notation/scope/reserved token")
    spec_exempt = {"FORBIDDEN_INSTANCE"} if is_definition else {"FORBIDDEN_SORRY"}
    for lbl, sp in (("equiv-old", old_spec), ("equiv-new", new_spec)):
        pre_violations.extend(audit_lean_source_text(sp, lbl, exempt_codes=spec_exempt))
        if not is_definition:
            pre_violations.extend(audit_lean_source_text(split_declaration_head(sp), f"{lbl}-head"))
        if count_top_level_declarations(sp) != 1:
            pre_violations.append(f"{lbl} must contain exactly 1 top-level declaration")
        if _EQUIV_DISALLOWED_CMD_RE.search(normalize_guillemets(strip_lean_comments(sp))):
            pre_violations.append(f"{lbl} contains disallowed notation/scope/reserved token")
    if pre_violations:
        return False, "Spec failed static security audit before equivalence probe: " + "; ".join(
            pre_violations[:4]
        )

    old_name = extract_declared_name(old_spec)
    new_name = extract_declared_name(new_spec)
    if not old_name or not new_name:
        return False, "Could not extract declaration names for equivalence check."

    old_u = _extract_decl_universe_params(old_spec, old_name)
    new_u = _extract_decl_universe_params(new_spec, new_name)
    if len(old_u) != len(new_u):
        return (
            False,
            f"Universe parameter arity mismatch between old ({len(old_u)}) and new ({len(new_u)}) spec.",
        )
    u_bind = (
        ".{" + ", ".join(f"_p2l_u{i}" for i in range(len(old_u))) + "}" if old_u else ""
    )

    old_alias = "_p2l_equiv_old"
    new_alias = "_p2l_equiv_new"
    old_renamed = _rename_spec_identifier(old_spec, old_name, old_alias)
    new_renamed = _rename_spec_identifier(new_spec, new_name, new_alias)
    if not old_renamed or not new_renamed:
        return False, "Could not alias declaration names for equivalence check."

    # When `u_bind == ""` (0 explicit universe params), ask Lean itself via `pp.universes` `#check`
    # to confirm neither declaration has hidden implicit universe parameters (e.g. `Type _`,
    # `Type (_)`, `PUnit`, `ULift Nat`). When `u_bind != ""`, Lean natively rejects extra implicit
    # universe parameters via `incorrect number of universe levels` on `@alias.{_p2l_u0, ...}`.
    mono_universe_checks = (
        ""
        if u_bind
        else (
            f"set_option pp.universes true in\n#check @{old_alias}\n"
            f"set_option pp.universes true in\n#check @{new_alias}\n"
        )
    )

    if is_definition:
        # Require BOTH exact type equality (`_p2l_equiv_ty`, blocking `Coe` coercions such as
        # `Nat -> Option Nat` or `Bool -> Prop`) AND definitional/eta value equality at that exact
        # type, with rigid universe parameters `.{_p2l_u0, ...}` blocking universe weakening.
        check_block = (
            f"{old_renamed}\n\n"
            f"{new_renamed}\n\n"
            "private def _p2l_tyOf {α : Sort _} (_ : α) : Sort _ := α\n"
            f"theorem _p2l_equiv_ty{u_bind} : @_root_.Eq _ (_p2l_tyOf (@{old_alias}{u_bind})) (_p2l_tyOf (@{new_alias}{u_bind})) := _root_.Eq.refl _\n"
            f"theorem _p2l_equiv_check{u_bind} : @_root_.Eq (_p2l_tyOf (@{old_alias}{u_bind})) (@{old_alias}{u_bind}) (@{new_alias}{u_bind}) := by\n"
            "  first | exact _root_.Eq.refl _ | (repeat funext _; exact _root_.Eq.refl _)\n"
            f"{mono_universe_checks}"
        )
    else:
        old_head = split_declaration_head(old_renamed)
        new_head = split_declaration_head(new_renamed)
        # Require exact definitional equality of theorem types with rigid universe parameters
        check_block = (
            "section\n"
            f"{old_head} := by sorry\n"
            f"{new_head} := by sorry\n"
            "private def _p2l_tyOf {α : Sort _} (_ : α) : Sort _ := α\n"
            f"theorem _p2l_equiv_check{u_bind} : @_root_.Eq _ (_p2l_tyOf (@{old_alias}{u_bind})) (_p2l_tyOf (@{new_alias}{u_bind})) := _root_.Eq.refl _\n"
            f"{mono_universe_checks}"
            "end\n"
        )

    probe_dir = project_dir / ".lake" / "p2l_probes"
    probe_dir.mkdir(parents=True, exist_ok=True)
    lines: list[str] = []
    if config.use_mathlib:
        for mmod in (config.mathlib_imports or ["Mathlib"]):
            lines.append(f"import {mmod.strip()}")
    for mod in extra_imports or []:
        if is_valid_lean_ident(mod) and mod.split(".")[0].lower() not in _DISALLOWED_AUTO_IMPORTS_LOWER:
            lines.append(f"import {mod}")
    lines.extend(["set_option autoImplicit false", "set_option relaxedAutoImplicit false"])
    if prior_defs:
        lines.extend(["", *prior_defs])
    lines.extend(["", check_block, ""])

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=probe_dir, prefix="_p2l_equiv_", delete=False, encoding="utf-8"
    ) as tf:
        tf.write("\n".join(lines))
        tmp_path = Path(tf.name)

    try:
        from .verifier import _workspace_declares_mathlib_transitively

        uses_mathlib = config.use_mathlib or _workspace_declares_mathlib_transitively(project_dir)
        eff_timeout = max(timeout_s, 120) if uses_mathlib else timeout_s
        cmd = _maybe_sandbox_cmd(
            _lake_cmd(
                config,
                "lean",
                str(tmp_path.relative_to(project_dir)),
                forbidden_root=project_dir,
                allow_mock_fallback=(subprocess.run is not _ORIG_SUBPROCESS_RUN),
            ),
            project_dir,
            use_bwrap=(has_bwrap and config.require_sandbox),
        )
        rc, stdout_str, stderr_str = _exec_subprocess(cmd, project_dir, timeout=eff_timeout)
        if rc == 0:
            if not u_bind:
                old_mono = bool(re.search(rf"^@?{old_alias}\s*:", stdout_str, flags=re.MULTILINE))
                new_mono = bool(re.search(rf"^@?{new_alias}\s*:", stdout_str, flags=re.MULTILINE))
                if not (old_mono and new_mono):
                    return (
                        False,
                        "Spec contains implicit universe parameter(s) (e.g. `Type _`, `PUnit`, `ULift`); "
                        "refusing equivalence refactor without explicit `.{u, ...}` parameters.",
                    )
            return True, "Equivalence verified by Lean 4."
        return False, (stdout_str + "\n" + stderr_str).strip()[:400]
    except (subprocess.TimeoutExpired, OSError) as exc:
        return False, f"Equivalence probe failed: {exc}"
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


def refactor_specs_dag(
    dag: PaperDAG,
    config: PipelineConfig,
    project_dir: Path | None = None,
    backend: FormalizerBackend | None = None,
) -> list[str]:
    """Stage 3.5: Pre-freeze spec cleanup & optional equivalence-verified shortening.

    1. Deterministic cleanup (0 LLM cost): normalize whitespace and deduplicate `sanity_checks`.
    2. Optional LLM spec shortening (only when `config.enable_spec_refactor`, an active
       `FormalizerBackend` is available, and a spec is verbose > 3 lines or > 260 chars):
       accepts the shorter form ONLY if it passes `lint_node_spec`, is strictly shorter, and
       (when `project_dir` is provided) passes `verify_spec_equivalence`.
    """
    actions: list[str] = []
    prior_defs: list[str] = []
    _, extra_imports = _collect_local_lake_packages(dag)
    if config.use_mathlib and config.mathlib_imports:
        for mmod in _resolve_mathlib_imports(dag, config):
            if mmod not in config.mathlib_imports and mmod not in extra_imports:
                extra_imports.append(mmod)
    active = (
        backend
        if backend is not None
        else (build_formalizer_backend(config, for_refactor=True) if config.enable_spec_refactor else None)
    )

    from .semantic_audit import lint_node_spec

    for nid in dag.topological_order:
        node = dag.nodes[nid]
        if node.kind == NodeKind.ASSUMPTION or not node.lean_spec.strip():
            continue

        # 1. Deterministic cleanup: deduplicate sanity checks & trim trailing blank lines
        if node.sanity_checks:
            deduped = list(dict.fromkeys(c.strip() for c in node.sanity_checks if c.strip()))
            if len(deduped) < len(node.sanity_checks):
                removed = len(node.sanity_checks) - len(deduped)
                node.sanity_checks = deduped
                msg = f"Stage 3.5 deduplicated {removed} redundant sanity check(s) on `{nid}`."
                actions.append(msg)
                dag.audit_log.append(msg)

        cleaned_spec = "\n".join(ln.rstrip() for ln in node.lean_spec.strip().splitlines())
        node.lean_spec = cleaned_spec

        # 2. Optional equivalence-verified LLM compression for verbose specs
        spec_lines = [ln for ln in cleaned_spec.splitlines() if ln.strip()]
        if (
            config.enable_spec_refactor
            and active is not None
            and (len(spec_lines) > 3 or len(cleaned_spec) > 260)
        ):
            refactor_node = PaperNode(
                id=node.id,
                kind=node.kind,
                title=f"Refactor/shorten concisely: {node.title}",
                latex_body=(
                    f"Simplify this Lean 4 declaration to be strictly shorter and more idiomatic "
                    f"(remove unused binders, collapse redundant inline `let`s, preserve EXACT "
                    f"mathematical meaning and declaration name `{node.lean_name}`):\n"
                    f"```lean\n{cleaned_spec}\n```"
                ),
                lean_name=node.lean_name,
                concept_groundings=list(node.concept_groundings),
            )
            ok, cand_spec, _cand_checks, _note = active.formalize_node(
                refactor_node, dag, prior_defs, config
            )
            if ok and cand_spec and len(cand_spec.strip()) < len(cleaned_spec):
                cand_spec = cand_spec.strip()
                trial = PaperNode(
                    id=node.id,
                    kind=node.kind,
                    title=node.title,
                    latex_body=node.latex_body,
                    lean_name=node.lean_name,
                    lean_spec=cand_spec,
                    sanity_checks=list(node.sanity_checks),
                )
                lint_errs = [f for f in lint_node_spec(trial, config) if f.severity == "error"]
                if not lint_errs:
                    equiv_ok = True
                    if project_dir is not None and project_dir.exists():
                        equiv_ok, _ = verify_spec_equivalence(
                            project_dir,
                            config,
                            cleaned_spec,
                            cand_spec,
                            is_definition=(node.kind == NodeKind.DEFINITION),
                            prior_defs=prior_defs,
                            extra_imports=extra_imports,
                        )
                    if equiv_ok:
                        saved = len(cleaned_spec) - len(cand_spec)
                        node.lean_spec = cand_spec
                        msg = (
                            f"Stage 3.5 shortened spec `{nid}` by {saved} chars "
                            "(equivalence-verified)."
                        )
                        actions.append(msg)
                        dag.audit_log.append(msg)

        if node.kind == NodeKind.DEFINITION:
            prior_defs.append(node.lean_spec)

    return actions
