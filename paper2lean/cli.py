"""Command-line interface for paper2lean."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import tomllib

from .config import PipelineConfig
from .formalizer import is_reparse_or_escape
from .models import PipelineMode
from .orchestrator import run_pipeline
from .verifier import (
    _workspace_declares_mathlib_transitively,
    is_official_lean_toolchain,
    verify_lean_project,
)


def _adopt_workspace_toolchain(workspace: Path, cfg: PipelineConfig) -> None:
    """Read `<workspace>/lean-toolchain` and detect `mathlib` require when `--config` is omitted."""
    tc_file = workspace / "lean-toolchain"
    try:
        if tc_file.is_file() and not is_reparse_or_escape(tc_file, workspace):
            lines = [ln.strip() for ln in tc_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
            if len(lines) == 1 and is_official_lean_toolchain(lines[0]):
                cfg.lean_toolchain = lines[0]
    except OSError:
        pass
    if _workspace_declares_mathlib_transitively(workspace):
        cfg.use_mathlib = True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="paper2lean",
        description="Single-machine dual-mode Paper-to-Lean-4 formalization pipeline",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    run_p = sub.add_parser("run", help="Run the full pipeline on a LaTeX paper")
    run_p.add_argument("tex", type=Path, help="Path to input .tex file")
    run_p.add_argument("--out", type=Path, required=True, help="Output Lean 4 workspace directory")
    run_p.add_argument("--config", type=Path, help="Optional TOML config file")
    run_p.add_argument(
        "--specs",
        type=Path,
        help="Optional JSON file mapping node IDs to formalized Lean specs & sanity checks",
    )
    run_p.add_argument(
        "--resume",
        action="store_true",
        help="Resume from existing pipeline_state.json in --out instead of re-ingesting",
    )
    run_p.add_argument(
        "--mode",
        choices=["interactive", "autonomous"],
        help="Override pipeline mode (interactive or autonomous)",
    )

    ver_p = sub.add_parser("verify", help="Run hardened Stage 6 verification on an existing workspace")
    ver_p.add_argument("workspace", type=Path, help="Path to Lean 4 workspace directory")
    ver_p.add_argument("--config", type=Path, help="Optional TOML config file")

    args = parser.parse_args(argv)
    try:
        cfg = PipelineConfig.from_toml(args.config) if args.config else PipelineConfig()
    except (OSError, tomllib.TOMLDecodeError, ValueError) as exc:
        print(f"Error loading config: {exc}")
        return 2

    if args.command == "run":
        if args.mode:
            cfg.mode = PipelineMode(args.mode)
        if args.resume:
            if not (args.out / "pipeline_state.json").exists():
                print(f"Error: cannot --resume, missing {args.out / 'pipeline_state.json'}")
                return 2
            if not args.config:
                _adopt_workspace_toolchain(args.out, cfg)
        elif not args.tex.exists():
            print(f"Error: input LaTeX file not found: {args.tex}")
            return 2
        if args.specs and not args.specs.exists():
            print(f"Error: specs JSON file not found: {args.specs}")
            return 2

        try:
            res = run_pipeline(
                args.tex,
                args.out,
                cfg,
                specs_json_path=args.specs,
                resume=args.resume,
            )
        except (
            OSError,
            ValueError,
            RuntimeError,
            KeyError,
            TypeError,
            AttributeError,
            json.JSONDecodeError,
        ) as exc:
            print(f"Pipeline error: {exc}")
            return 1

        print(f"Blueprint written to:    {res.blueprint_path}")
        print(f"Audit report written to: {res.audit_report_path}")
        if res.companion_tex_path is not None:
            print(f"Companion LaTeX:         {res.companion_tex_path}")
        if not res.semantic_passed:
            print(
                "Pipeline paused/blocked at Stage 4 Semantic Faithfulness Gate "
                "(provide --specs <file.json> or fix findings in AUDIT_REPORT.md, then --resume)."
            )
            return 2
        if res.verification and res.verification.accepted:
            print("SUCCESS: Hardened Lean 4 verification ACCEPTED (0 sorry, clean axioms).")
            return 0
        print("Verification did not pass. See AUDIT_REPORT.md for details.")
        return 1

    if args.command == "verify":
        if not args.workspace.exists():
            print(f"Error: workspace directory not found: {args.workspace}")
            return 2
        if not args.config:
            _adopt_workspace_toolchain(args.workspace, cfg)
        try:
            rep = verify_lean_project(args.workspace, cfg)
        except (OSError, ValueError, RuntimeError) as exc:
            print(f"Verification error: {exc}")
            return 1
        print(json.dumps(rep.to_dict(), indent=2))
        return 0 if rep.accepted else 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
