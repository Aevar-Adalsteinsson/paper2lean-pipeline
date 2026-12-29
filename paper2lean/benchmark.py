"""Reproducible multi-field end-to-end benchmark harness for paper2lean.

Evaluates Stages 1-7 across curated or user-supplied LaTeX papers in either:
  - `oracle` mode: supplies curated `--specs` JSON to benchmark ingestion, retrieval grounding,
    semantic audit, Tier-0/Tier-2 proving, Stage 5.5 minimization, Stage 6 verification, and
    Stage 7 Golden Library/companion LaTeX export end-to-end.
  - `auto` mode: runs without `--specs` using the configured LLM/CLI backend (`openai_compat`
    or `cli_agent`) to benchmark full autoformalization + neural proving + verification.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
import json
import os
from pathlib import Path
import time

from .config import PipelineConfig
from .formalizer import FormalizerBackend, safe_write_text, unfreeze_specs
from .models import NodeKind, NodeStatus, PipelineMode
from .orchestrator import run_pipeline
from .prover import ProverBackend
from .verifier import _get_or_build_comparator_binary


@dataclass
class BenchmarkTask:
    id: str
    field: str
    title: str
    tex_path: Path
    specs_path: Path | None = None
    use_mathlib: bool = False
    mathlib_imports: list[str] = field(default_factory=list)
    tags: list[str] = field(default_factory=list)


@dataclass
class BenchmarkTaskResult:
    task_id: str
    field: str
    title: str
    mode: str
    status: str  # "PASS" | "SEMANTIC_BLOCKED" | "VERIFY_FAILED" | "ERROR"
    ingested_nodes: int = 0
    definitions: int = 0
    theorems: int = 0
    prerequisites_scheduled: int = 0
    retrieval_hits: int = 0
    grounded_defs: int = 0
    semantic_passed: bool = False
    semantic_errors: int = 0
    semantic_warnings: int = 0
    proved_total: int = 0
    proved_tier0: int = 0
    proved_tier2: int = 0
    proved_provided: int = 0
    failed_nodes: int = 0
    conjectures_skipped: int = 0
    proof_lines_before: int = 0
    proof_lines_after: int = 0
    compression_pct: float = 0.0
    avg_faithfulness: float = 0.0
    credit_rate: float = 0.0
    open_faults: int = 0
    verified_accepted: bool = False
    sandboxed: bool = False
    axioms_used: list[str] = field(default_factory=list)
    wall_seconds: float = 0.0
    error: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass
class BenchmarkSuiteReport:
    mode: str
    backend: str
    lean_toolchain: str
    tasks: list[BenchmarkTaskResult]
    total_wall_seconds: float
    json_report_path: Path
    markdown_report_path: Path

    @property
    def passed_count(self) -> int:
        return sum(1 for t in self.tasks if t.verified_accepted)

    def to_dict(self) -> dict:
        total = len(self.tasks)
        passed = self.passed_count
        total_thms = sum(t.theorems for t in self.tasks)
        total_proved = sum(t.proved_total for t in self.tasks)
        total_t0 = sum(t.proved_tier0 for t in self.tasks)
        total_t2 = sum(t.proved_tier2 for t in self.tasks)
        total_prov = sum(t.proved_provided for t in self.tasks)
        loc_before = sum(t.proof_lines_before for t in self.tasks)
        loc_after = sum(t.proof_lines_after for t in self.tasks)
        agg_comp = (
            round(100.0 * (loc_before - loc_after) / loc_before, 1)
            if loc_before > 0
            else 0.0
        )
        return {
            "mode": self.mode,
            "backend": self.backend,
            "lean_toolchain": self.lean_toolchain,
            "summary": {
                "tasks_total": total,
                "tasks_verified": passed,
                "task_pass_rate": round(passed / total, 4) if total else 0.0,
                "theorems_total": total_thms,
                "theorems_proved": total_proved,
                "proved_tier0": total_t0,
                "proved_tier2": total_t2,
                "proved_provided": total_prov,
                "proof_lines_before": loc_before,
                "proof_lines_after": loc_after,
                "compression_pct": agg_comp,
                "total_wall_seconds": round(self.total_wall_seconds, 2),
            },
            "tasks": [t.to_dict() for t in self.tasks],
        }


def load_benchmark_manifest(manifest_path: Path) -> list[BenchmarkTask]:
    """Load a benchmark suite JSON manifest (`{"tasks": [...]}` or `[...]`)."""
    mp = manifest_path.resolve()
    raw = json.loads(mp.read_text(encoding="utf-8"))
    items = raw.get("tasks") if isinstance(raw, dict) else raw
    if not isinstance(items, list) or not items:
        raise ValueError(f"Benchmark manifest {manifest_path} must contain a non-empty `tasks` list.")

    base = mp.parent
    tasks: list[BenchmarkTask] = []
    seen_ids: set[str] = set()
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"Benchmark entry #{idx} must be a JSON object.")
        tid = str(item.get("id", "")).strip()
        if not tid or tid in seen_ids:
            raise ValueError(f"Benchmark entry #{idx} has missing or duplicate id: {tid!r}")
        seen_ids.add(tid)
        tex_raw = str(item.get("tex", "")).strip()
        if not tex_raw:
            raise ValueError(f"Benchmark task `{tid}` missing `tex` path.")
        tex_p = (base / tex_raw).resolve() if not Path(tex_raw).is_absolute() else Path(tex_raw)
        specs_raw = item.get("specs")
        specs_p: Path | None = None
        if isinstance(specs_raw, str) and specs_raw.strip():
            specs_p = (
                (base / specs_raw).resolve()
                if not Path(specs_raw).is_absolute()
                else Path(specs_raw)
            )
        tasks.append(
            BenchmarkTask(
                id=tid,
                field=str(item.get("field", "general")).strip() or "general",
                title=str(item.get("title", tid)).strip() or tid,
                tex_path=tex_p,
                specs_path=specs_p,
                use_mathlib=bool(item.get("use_mathlib", False)),
                mathlib_imports=[str(m) for m in item.get("mathlib_imports", []) if str(m).strip()],
                tags=[str(t) for t in item.get("tags", []) if str(t).strip()],
            )
        )
    return tasks


def format_benchmark_markdown(report: BenchmarkSuiteReport) -> str:
    data = report.to_dict()
    s = data["summary"]
    lines = [
        "# paper2lean Benchmark Report",
        "",
        f"- **Mode:** `{report.mode}`",
        f"- **Backend:** `{report.backend}`",
        f"- **Toolchain:** `{report.lean_toolchain}`",
        f"- **Verified Tasks:** `{s['tasks_verified']}/{s['tasks_total']}` ({100.0 * s['task_pass_rate']:.1f}%)",
        f"- **Theorems Proved:** `{s['theorems_proved']}/{s['theorems_total']}` "
        f"(Tier 0: `{s['proved_tier0']}`, Tier 2: `{s['proved_tier2']}`, Provided: `{s['proved_provided']}`)",
        f"- **Proof Minimization:** `{s['proof_lines_before']} → {s['proof_lines_after']}` lines "
        f"({s['compression_pct']:.1f}% reduction)",
        f"- **Total Wall Time:** `{s['total_wall_seconds']:.2f}s`",
        "",
        "## Per-Task Scoreboard",
        "",
        "| Task | Field | Status | Nodes (D/T) | Hits/Grd | Proved (T0/T2/Prov) | LOC (Before→After) | Faithfulness | Verified | Time |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]
    for t in report.tasks:
        ver_str = "PASS" if t.verified_accepted else "FAIL"
        if t.verified_accepted and t.sandboxed:
            ver_str = "PASS (bwrap)"
        loc_str = f"{t.proof_lines_before}→{t.proof_lines_after}"
        lines.append(
            f"| `{t.task_id}` | {t.field} | `{t.status}` | "
            f"{t.ingested_nodes} ({t.definitions}/{t.theorems}) | "
            f"{t.retrieval_hits}/{t.grounded_defs} | "
            f"{t.proved_total}/{t.theorems} ({t.proved_tier0}/{t.proved_tier2}/{t.proved_provided}) | "
            f"{loc_str} ({t.compression_pct:.0f}%) | "
            f"{100.0 * t.avg_faithfulness:.0f}% | {ver_str} | {t.wall_seconds:.1f}s |"
        )

    # Per-field aggregation
    by_field: dict[str, list[BenchmarkTaskResult]] = {}
    for t in report.tasks:
        by_field.setdefault(t.field, []).append(t)
    lines.extend(
        [
            "",
            "## Breakdown by Mathematical Field",
            "",
            "| Field | Tasks Verified | Theorems Proved | Avg Faithfulness | Wall Time |",
            "|---|---|---|---|---|",
        ]
    )
    for fld, grp in sorted(by_field.items()):
        v_cnt = sum(1 for x in grp if x.verified_accepted)
        p_cnt = sum(x.proved_total for x in grp)
        t_cnt = sum(x.theorems for x in grp)
        avg_f = sum(x.avg_faithfulness for x in grp) / len(grp) if grp else 0.0
        wt = sum(x.wall_seconds for x in grp)
        lines.append(f"| {fld} | {v_cnt}/{len(grp)} | {p_cnt}/{t_cnt} | {100.0 * avg_f:.0f}% | {wt:.1f}s |")

    errors = [t for t in report.tasks if t.error]
    if errors:
        lines.extend(["", "## Errors & Failure Notes", ""])
        for t in errors:
            lines.append(f"- **`{t.task_id}`** (`{t.status}`): {t.error}")
    lines.append("")
    return "\n".join(lines)


def run_benchmark_suite(
    manifest_path: Path,
    out_dir: Path,
    config: PipelineConfig,
    mode: str = "oracle",
    task_filter: str | None = None,
    formalizer_backend: FormalizerBackend | None = None,
    prover_backend: ProverBackend | None = None,
    extra_library_indices: dict[str, Path] | None = None,
    workers: int = 0,
) -> BenchmarkSuiteReport:
    """Execute a benchmark manifest end-to-end and write `benchmark_results.json` + `BENCHMARK_REPORT.md`.

    When `workers <= 0`, runs independent tasks concurrently with up to `min(len(tasks), max(1, cpu//2), 4)`
    workers while preserving deterministic manifest order in the exported reports.
    """
    if mode not in {"oracle", "auto"}:
        raise ValueError(f"Unsupported benchmark mode: {mode!r} (expected 'oracle' or 'auto').")

    tasks = load_benchmark_manifest(manifest_path)
    if task_filter:
        flt = task_filter.strip().lower()
        tasks = [
            t
            for t in tasks
            if flt in t.id.lower()
            or flt in t.field.lower()
            or any(flt in tag.lower() for tag in t.tags)
        ]
        if not tasks:
            raise ValueError(f"No benchmark tasks matched filter {task_filter!r}.")

    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    suite_t0 = time.monotonic()

    # Pre-warm the cached compiled native comparator once before parallel fan-out
    if len(tasks) > 1:
        _get_or_build_comparator_binary(config, out_dir)

    def _run_one_task(task: BenchmarkTask) -> BenchmarkTaskResult:
        task_ws = out_dir / task.id
        if task_ws.exists():
            unfreeze_specs(task_ws)
        task_cfg = replace(
            config,
            mode=PipelineMode.AUTONOMOUS,
            use_mathlib=(config.use_mathlib or task.use_mathlib),
            mathlib_imports=list(dict.fromkeys([*config.mathlib_imports, *task.mathlib_imports])),
            autoformalize=(mode == "auto"),
        )
        specs_arg = task.specs_path if mode == "oracle" else None
        t0 = time.monotonic()
        try:
            run_res = run_pipeline(
                task.tex_path,
                task_ws,
                task_cfg,
                specs_json_path=specs_arg,
                formalizer_backend=formalizer_backend,
                prover_backend=prover_backend,
                extra_library_indices=extra_library_indices,
                resume=False,
            )
            elapsed = round(time.monotonic() - t0, 2)
            dag = run_res.dag
            nodes = [dag.nodes[nid] for nid in dag.topological_order]
            defs = [n for n in nodes if n.kind == NodeKind.DEFINITION]
            thms = [
                n
                for n in nodes
                if n.kind not in {NodeKind.DEFINITION, NodeKind.ASSUMPTION}
            ]
            prereqs = [n for n in nodes if n.kind == NodeKind.PREREQUISITE]
            sem_errs = sum(1 for f in run_res.semantic_findings if f.severity == "error")
            sem_warns = sum(1 for f in run_res.semantic_findings if f.severity == "warning")
            proved_t0 = 0
            proved_t2 = 0
            proved_prov = 0
            for n in thms:
                if n.status not in {NodeStatus.PROVED, NodeStatus.VERIFIED}:
                    continue
                tl = (n.proved_by_tier or "").strip().lower()
                if tl.startswith("tier0") or tl.startswith("tier 0"):
                    proved_t0 += 1
                elif tl == "provided":
                    proved_prov += 1
                else:
                    proved_t2 += 1
            proved_tot = proved_t0 + proved_t2 + proved_prov
            failed_cnt = sum(1 for n in thms if n.status == NodeStatus.FAILED)
            conj_skip = sum(1 for n in thms if n.is_conjecture)
            loc_b = sum(n.proof_lines_before_min for n in thms if n.proof_lines_before_min > 0)
            loc_a = sum(n.proof_lines_after_min for n in thms if n.proof_lines_after_min > 0)
            comp_pct = round(100.0 * (loc_b - loc_a) / loc_b, 1) if loc_b > 0 else 0.0
            scored_nodes = [n for n in nodes if n.kind != NodeKind.ASSUMPTION]
            avg_faith = (
                round(sum(n.faithfulness_score for n in scored_nodes) / len(scored_nodes), 3)
                if scored_nodes
                else 0.0
            )
            cred_rate = (
                round(sum(1 for n in scored_nodes if n.proof_credited) / len(scored_nodes), 3)
                if scored_nodes
                else 0.0
            )
            open_faults = sum(1 for f in dag.known_faults if not f.repaired)
            ver = run_res.verification
            accepted = bool(ver and ver.accepted)
            if not run_res.semantic_passed:
                status = "SEMANTIC_BLOCKED"
                err_msg = "; ".join(
                    f"{f.node_id}:{f.code}" for f in run_res.semantic_findings if f.severity == "error"
                )[:400]
            elif accepted:
                status = "PASS"
                err_msg = ""
            else:
                status = "VERIFY_FAILED"
                err_msg = "; ".join(ver.errors[:3])[:400] if ver else "Verification did not run."

            return BenchmarkTaskResult(
                task_id=task.id,
                field=task.field,
                title=task.title,
                mode=mode,
                status=status,
                ingested_nodes=len(nodes),
                definitions=len(defs),
                theorems=len(thms),
                prerequisites_scheduled=len(prereqs),
                retrieval_hits=sum(len(n.library_hits) for n in nodes),
                grounded_defs=sum(1 for n in defs if n.concept_groundings),
                semantic_passed=run_res.semantic_passed,
                semantic_errors=sem_errs,
                semantic_warnings=sem_warns,
                proved_total=proved_tot,
                proved_tier0=proved_t0,
                proved_tier2=proved_t2,
                proved_provided=proved_prov,
                failed_nodes=failed_cnt,
                conjectures_skipped=conj_skip,
                proof_lines_before=loc_b,
                proof_lines_after=loc_a,
                compression_pct=comp_pct,
                avg_faithfulness=avg_faith,
                credit_rate=cred_rate,
                open_faults=open_faults,
                verified_accepted=accepted,
                sandboxed=bool(ver and ver.sandboxed),
                axioms_used=list(ver.axioms_used) if ver else [],
                wall_seconds=elapsed,
                error=err_msg,
            )
        except Exception as exc:
            elapsed = round(time.monotonic() - t0, 2)
            return BenchmarkTaskResult(
                task_id=task.id,
                field=task.field,
                title=task.title,
                mode=mode,
                status="ERROR",
                wall_seconds=elapsed,
                error=str(exc)[:400],
            )

    eff_workers = (
        workers
        if workers > 0
        else min(len(tasks), max(1, (os.cpu_count() or 2) // 2), 4)
    )
    if eff_workers > 1 and len(tasks) > 1:
        with ThreadPoolExecutor(max_workers=eff_workers) as pool:
            results = list(pool.map(_run_one_task, tasks))
    else:
        results = [_run_one_task(t) for t in tasks]

    total_wall = round(time.monotonic() - suite_t0, 2)
    json_path = out_dir / "benchmark_results.json"
    md_path = out_dir / "BENCHMARK_REPORT.md"
    report = BenchmarkSuiteReport(
        mode=mode,
        backend=config.prover_backend,
        lean_toolchain=config.lean_toolchain,
        tasks=results,
        total_wall_seconds=total_wall,
        json_report_path=json_path,
        markdown_report_path=md_path,
    )
    safe_write_text(json_path, json.dumps(report.to_dict(), indent=2) + "\n", out_dir)
    safe_write_text(md_path, format_benchmark_markdown(report), out_dir)
    return report
