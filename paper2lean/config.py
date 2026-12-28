"""Configuration loader for paper2lean (stdlib tomllib only, strict type & bounds validation)."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import tomllib
from typing import Any

from .lean_syntax import is_official_lean_toolchain, is_valid_lean_ident
from .models import PipelineMode

_ALLOWED_BACKENDS: frozenset[str] = frozenset({"symbolic_only", "cli_agent", "openai_compat"})
_ALLOWED_EXTRA_KERNEL_NAMES: frozenset[str] = frozenset(
    {"lean4lean", "nanoda_bin", "leanchecker", "leanchecker-paranoid"}
)
_ALLOWED_LEAN_KERNEL_FLAGS: frozenset[str] = frozenset({"--fresh", "--verbose"})
_DISALLOWED_IMPORT_PREFIXES_LOWER: frozenset[str] = frozenset(
    {"lean", "lake", "leanchecker", "specs"}
)

_ALLOWED_TOML_KEYS: dict[str, set[str]] = {
    "pipeline": {
        "mode",
        "lean_toolchain",
        "use_mathlib",
        "mathlib_rev",
        "mathlib_imports",
        "max_repair_turns",
        "autoformalize",
        "enable_spec_refactor",
        "export_golden_library_bundle",
    },
    "retrieval": {
        "secondary_libraries",
        "enable_lean_explore",
        "local_library_paths",
    },
    "prover": {
        "tier0_tactics",
        "tier0_timeout_seconds",
        "backend",
        "cli_command",
        "api_base_url",
        "api_model",
        "api_key_env",
        "max_tokens_per_node",
        "enable_proof_minimization",
        "enable_llm_proof_golf",
        "proof_golf_min_lines",
    },
    "verification": {
        "permitted_axioms",
        "allowed_import_prefixes",
        "require_sandbox",
        "paranoid_kernels",
        "require_non_vacuity_witnesses",
        "junk_value_strict",
        "extra_kernels",
        "faithfulness_threshold",
    },
}


def _expect_bool(val: Any, key: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"Config key `{key}` must be a boolean, got {type(val).__name__}")
    return val


def _expect_pos_int(val: Any, key: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val <= 0:
        raise ValueError(f"Config key `{key}` must be a positive integer, got {val!r}")
    return val


def _expect_str(val: Any, key: str) -> str:
    if not isinstance(val, str):
        raise ValueError(f"Config key `{key}` must be a string, got {type(val).__name__}")
    return val


def _expect_str_list(val: Any, key: str) -> list[str]:
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise ValueError(f"Config key `{key}` must be a list of strings, got {val!r}")
    return list(val)


def validate_extra_kernel_argv(row: list[str], key: str = "extra_kernels") -> list[str]:
    """Validate an external kernel argv against the binary & argument allowlists (blocks `--help`/CWD/path hijacks)."""
    if not isinstance(row, list) or len(row) < 2 or not all(isinstance(x, str) and x.strip() for x in row):
        raise ValueError(
            f"Config key `{key}` entry {row!r} must be a non-empty argv `[kernel_binary, target_arg, ...]`."
        )
    exe = row[0].strip()
    if "/" in exe or "\\" in exe or ":" in exe:
        raise ValueError(
            f"Config key `{key}` binary `{exe!r}` must be a bare allowlisted kernel name on PATH "
            f"(no path separators): {sorted(_ALLOWED_EXTRA_KERNEL_NAMES)}"
        )
    stem = exe[:-4].lower() if exe.lower().endswith(".exe") else exe.lower()
    if stem not in _ALLOWED_EXTRA_KERNEL_NAMES:
        raise ValueError(
            f"Config key `{key}` binary `{exe!r}` is not an allowlisted Lean 4 kernel; "
            f"expected one of {sorted(_ALLOWED_EXTRA_KERNEL_NAMES)}"
        )
    args = [a.strip() for a in row[1:]]
    if stem == "nanoda_bin":
        rel_arg = Path(args[0]) if args else Path()
        if (
            len(args) != 1
            or not rel_arg.parts
            or args[0].startswith(("-", "/", "\\"))
            or rel_arg.is_absolute()
            or bool(rel_arg.drive)
            or ":" in args[0]
            or ".." in rel_arg.parts
        ):
            raise ValueError(
                f"Config key `{key}` `nanoda_bin` requires exactly 1 safe relative export file inside workspace, got {args!r}"
            )
    else:
        mods: list[str] = []
        for arg in args:
            if arg.startswith("-"):
                if arg not in _ALLOWED_LEAN_KERNEL_FLAGS:
                    raise ValueError(
                        f"Config key `{key}` flag `{arg!r}` is disallowed for `{stem}`; "
                        f"allowed flags: {sorted(_ALLOWED_LEAN_KERNEL_FLAGS)}"
                    )
            else:
                if not is_valid_lean_ident(arg):
                    raise ValueError(
                        f"Config key `{key}` module target `{arg!r}` is not a valid Lean module identifier."
                    )
                mods.append(arg)
        if "Proofs.Solution" not in mods:
            raise ValueError(
                f"Config key `{key}` for `{stem}` must check `Proofs.Solution` (got modules {mods!r})."
            )
    return [exe, *args]


def _expect_str_list_list(val: Any, key: str) -> list[list[str]]:
    if not isinstance(val, list):
        raise ValueError(f"Config key `{key}` must be a list of non-empty string argv lists, got {val!r}")
    return [validate_extra_kernel_argv(row, key) for row in val]


def _expect_unit_float(val: Any, key: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)) or not (0.0 <= float(val) <= 1.0):
        raise ValueError(f"Config key `{key}` must be a number in [0.0, 1.0], got {val!r}")
    return float(val)


@dataclass
class PipelineConfig:
    mode: PipelineMode = PipelineMode.INTERACTIVE
    lean_toolchain: str = "leanprover/lean4:v4.37.0-rc1"
    use_mathlib: bool = False
    mathlib_rev: str = "v4.37.0-rc1"
    mathlib_imports: list[str] = field(default_factory=list)
    max_repair_turns: int = 5
    autoformalize: bool = True
    enable_spec_refactor: bool = True
    export_golden_library_bundle: bool = True

    # Retrieval / cross-library fallback (search 1-2 secondary libs, else formalize from scratch)
    secondary_libraries: list[str] = field(default_factory=lambda: ["atlas", "paperlib"])
    enable_lean_explore: bool = True
    local_library_paths: list[str] = field(default_factory=list)

    # Proving
    tier0_tactics: list[str] = field(
        default_factory=lambda: ["grind", "omega", "simp", "decide", "rfl"]
    )
    tier0_timeout_seconds: int = 15
    prover_backend: str = "symbolic_only"  # "symbolic_only" | "cli_agent" | "openai_compat"
    cli_command: list[str] = field(default_factory=list)
    api_base_url: str = ""
    api_model: str = ""
    api_key_env: str = "LLM_API_KEY"
    max_tokens_per_node: int = 16000
    enable_proof_minimization: bool = True
    enable_llm_proof_golf: bool = True
    proof_golf_min_lines: int = 8

    # Verification
    permitted_axioms: list[str] = field(
        default_factory=lambda: ["propext", "Quot.sound", "Classical.choice"]
    )
    allowed_import_prefixes: list[str] = field(default_factory=list)
    require_sandbox: bool = False
    paranoid_kernels: bool = False
    require_non_vacuity_witnesses: bool = True
    junk_value_strict: bool = True
    extra_kernels: list[list[str]] = field(default_factory=list)
    faithfulness_threshold: float = 0.70

    def __post_init__(self) -> None:
        if not is_official_lean_toolchain(self.lean_toolchain):
            raise ValueError(
                f"Invalid or non-official lean_toolchain {self.lean_toolchain!r}; "
                "must match official `leanprover/lean4` release/channel."
            )
        if self.prover_backend not in _ALLOWED_BACKENDS:
            raise ValueError(
                f"Invalid prover_backend {self.prover_backend!r}; expected one of {sorted(_ALLOWED_BACKENDS)}"
            )
        _expect_pos_int(self.max_repair_turns, "max_repair_turns")
        _expect_pos_int(self.tier0_timeout_seconds, "tier0_timeout_seconds")
        _expect_pos_int(self.max_tokens_per_node, "max_tokens_per_node")
        _expect_pos_int(self.proof_golf_min_lines, "proof_golf_min_lines")
        _expect_unit_float(self.faithfulness_threshold, "faithfulness_threshold")
        _expect_str_list_list(self.extra_kernels, "extra_kernels")
        for pref in self.allowed_import_prefixes:
            cleaned = pref.rstrip(".")
            if not is_valid_lean_ident(cleaned):
                raise ValueError(f"Invalid allowed_import_prefixes entry: {pref!r}")
            top = cleaned.split(".")[0].lower()
            if top in _DISALLOWED_IMPORT_PREFIXES_LOWER:
                raise ValueError(
                    f"allowed_import_prefixes cannot permit meta/compiler namespace {pref!r}"
                )
        for mmod in self.mathlib_imports:
            cleaned = mmod.strip()
            if not is_valid_lean_ident(cleaned) or not (
                cleaned == "Mathlib" or cleaned.startswith("Mathlib.")
            ):
                raise ValueError(
                    f"Invalid mathlib_imports entry {mmod!r}; must be `Mathlib` or `Mathlib.<Submodule>`."
                )

    @classmethod
    def from_toml(cls, path: Path) -> "PipelineConfig":
        raw = tomllib.loads(path.read_text(encoding="utf-8"))
        for section, body in raw.items():
            if section not in _ALLOWED_TOML_KEYS:
                raise ValueError(f"Unknown TOML section [{section}] in {path}")
            if not isinstance(body, dict):
                raise ValueError(f"TOML section [{section}] must be a table in {path}")
            unknown = set(body) - _ALLOWED_TOML_KEYS[section]
            if unknown:
                raise ValueError(f"Unknown key(s) {sorted(unknown)} in [{section}] of {path}")

        d = cls()
        p = raw.get("pipeline", {})
        r = raw.get("retrieval", {})
        pr = raw.get("prover", {})
        v = raw.get("verification", {})
        return cls(
            mode=PipelineMode(_expect_str(p.get("mode", d.mode.value), "pipeline.mode")),
            lean_toolchain=_expect_str(
                p.get("lean_toolchain", d.lean_toolchain), "pipeline.lean_toolchain"
            ),
            use_mathlib=_expect_bool(p.get("use_mathlib", d.use_mathlib), "pipeline.use_mathlib"),
            mathlib_rev=_expect_str(p.get("mathlib_rev", d.mathlib_rev), "pipeline.mathlib_rev"),
            mathlib_imports=_expect_str_list(
                p.get("mathlib_imports", list(d.mathlib_imports)), "pipeline.mathlib_imports"
            ),
            max_repair_turns=_expect_pos_int(
                p.get("max_repair_turns", d.max_repair_turns), "pipeline.max_repair_turns"
            ),
            autoformalize=_expect_bool(
                p.get("autoformalize", d.autoformalize), "pipeline.autoformalize"
            ),
            enable_spec_refactor=_expect_bool(
                p.get("enable_spec_refactor", d.enable_spec_refactor),
                "pipeline.enable_spec_refactor",
            ),
            export_golden_library_bundle=_expect_bool(
                p.get("export_golden_library_bundle", d.export_golden_library_bundle),
                "pipeline.export_golden_library_bundle",
            ),
            secondary_libraries=_expect_str_list(
                r.get("secondary_libraries", d.secondary_libraries),
                "retrieval.secondary_libraries",
            ),
            enable_lean_explore=_expect_bool(
                r.get("enable_lean_explore", d.enable_lean_explore),
                "retrieval.enable_lean_explore",
            ),
            local_library_paths=_expect_str_list(
                r.get("local_library_paths", d.local_library_paths),
                "retrieval.local_library_paths",
            ),
            tier0_tactics=_expect_str_list(
                pr.get("tier0_tactics", d.tier0_tactics), "prover.tier0_tactics"
            ),
            tier0_timeout_seconds=_expect_pos_int(
                pr.get("tier0_timeout_seconds", d.tier0_timeout_seconds),
                "prover.tier0_timeout_seconds",
            ),
            prover_backend=_expect_str(
                pr.get("backend", d.prover_backend), "prover.backend"
            ),
            cli_command=_expect_str_list(
                pr.get("cli_command", d.cli_command), "prover.cli_command"
            ),
            api_base_url=_expect_str(
                pr.get("api_base_url", d.api_base_url), "prover.api_base_url"
            ),
            api_model=_expect_str(pr.get("api_model", d.api_model), "prover.api_model"),
            api_key_env=_expect_str(pr.get("api_key_env", d.api_key_env), "prover.api_key_env"),
            max_tokens_per_node=_expect_pos_int(
                pr.get("max_tokens_per_node", d.max_tokens_per_node),
                "prover.max_tokens_per_node",
            ),
            enable_proof_minimization=_expect_bool(
                pr.get("enable_proof_minimization", d.enable_proof_minimization),
                "prover.enable_proof_minimization",
            ),
            enable_llm_proof_golf=_expect_bool(
                pr.get("enable_llm_proof_golf", d.enable_llm_proof_golf),
                "prover.enable_llm_proof_golf",
            ),
            proof_golf_min_lines=_expect_pos_int(
                pr.get("proof_golf_min_lines", d.proof_golf_min_lines),
                "prover.proof_golf_min_lines",
            ),
            permitted_axioms=_expect_str_list(
                v.get("permitted_axioms", d.permitted_axioms), "verification.permitted_axioms"
            ),
            allowed_import_prefixes=_expect_str_list(
                v.get("allowed_import_prefixes", d.allowed_import_prefixes),
                "verification.allowed_import_prefixes",
            ),
            require_sandbox=_expect_bool(
                v.get("require_sandbox", d.require_sandbox), "verification.require_sandbox"
            ),
            paranoid_kernels=_expect_bool(
                v.get("paranoid_kernels", d.paranoid_kernels), "verification.paranoid_kernels"
            ),
            require_non_vacuity_witnesses=_expect_bool(
                v.get("require_non_vacuity_witnesses", d.require_non_vacuity_witnesses),
                "verification.require_non_vacuity_witnesses",
            ),
            junk_value_strict=_expect_bool(
                v.get("junk_value_strict", d.junk_value_strict), "verification.junk_value_strict"
            ),
            extra_kernels=_expect_str_list_list(
                v.get("extra_kernels", list(d.extra_kernels)), "verification.extra_kernels"
            ),
            faithfulness_threshold=_expect_unit_float(
                v.get("faithfulness_threshold", d.faithfulness_threshold),
                "verification.faithfulness_threshold",
            ),
        )
