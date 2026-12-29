# paper2lean — Single-Machine Paper-to-Lean-4 Formalization Pipeline

A lightweight, single-machine, zero-runtime-dependency Python 3.11+ pipeline for formalizing mathematical research papers (`.tex`) into concise, kernel-verified **Lean 4** code (`v4.35+` / `v4.37.0-rc1` + **Mathlib4**), complete with an auto-generated **Proof Logic Companion** LaTeX document (`proof_companion.tex`).

## Pipeline Architecture (Stages 1–7)

1. **Stage 1 — LaTeX Ingestion & Dependency DAG (`paper2lean/ingest.py`):**
   - Extracts definitions, lemmas, observations, claims, propositions, theorems, corollaries, standing assumptions, and deferred/multi-target proofs into a topologically sorted DAG.
   - Handles real-world arXiv LaTeX conventions across diverse fields (UTF-8 / `cp1252` / `latin-1` fallback, preamble `\newtheorem` aliases, zero-arg environment wrapper macros like `\bt`/`\et`, 1-arg reference wrapper macros like `\thmref`/`\proref`, non-destructive duplicate `\label` disambiguation, and cycle-safe dependency inference).
2. **Stage 2 — Cross-Library Prerequisite Lookup & Definition Grounding (`paper2lean/retrieval.py`):**
   - Searches Mathlib4 / Core Lean plus up to 2 secondary Lean 4 libraries (`ATLAS`, `PaperLib`, local `.lean`/JSON indexes, or optional `lean-explore`).
   - Falls back to injecting an upstream `PREREQUISITE` node formalized from scratch—never introducing unproved `@[megatheorem]` axioms.
3. **Stage 3 & 3.5 — Autoformalization, Workspace Scaffolding, & Equivalence-Verified Spec Refactoring (`paper2lean/formalizer.py`):**
   - Separates read-only frozen specifications (`Specs/Defs.lean`, `Specs/Challenge.lean`, `Specs/Sanity.lean`) from prover-writable proofs (`Proofs/Solution.lean`).
   - Supports targeted `mathlib_imports` (automatically augmented with clean retrieved `Mathlib.*` modules from Stage 2) and automatic Mathlib cache recovery (`lake exe cache get`).
   - **Stage 3.5 (`refactor_specs_dag`):** Shortens verbose LLM-generated specs before freeze and verifies strict definitional/type equivalence in Lean 4 (`@_root_.Eq` + rigid universe parameters + `set_option pp.universes true` guard).
4. **Stage 4 — Semantic Faithfulness & Anti-Vacuity Gate (`paper2lean/semantic_audit.py`):**
   - Guard-aware junk-value linter (`Nat` subtraction, division by zero including `(n : ℝ)` ascriptions and positive lower bounds like `1 < p`, `Real.sqrt`, `Real.log`, partial `!` accessors), non-vacuity witness checks, unused-binder lint, and duplicate-definition detection.
   - Freezes `Specs/`, `lakefile.toml`, `lean-toolchain`, and `comparator.json` with read-only permissions and a SHA-256 manifest (`.specs_manifest.json`).
5. **Stage 5 & 5.5 — Tiered Proving & Proof Minimization (`paper2lean/prover.py`):**
   - **Tier 0 (0 LLM cost):** Batched single-invocation screening of native Lean 4 tactics (`grind`, `omega`, `simp`, `decide`, `rfl`).
   - **Tier 2 (Frontier Agent / LLM):** Pluggable `CLIAgentBackend` (Claude Code / Codex / Gemini CLI + `.mcp.json`) or `OpenAICompatBackend` with bounded compiler-feedback repair turns (filtering Lake 4.37 module-system warning noise so the model always sees the real Lean `error:`), per-candidate hygiene/signature/axiom checks, and workspace/package tamper detection.
   - **Stage 5.5 (`minimize_lean_proof`):** Deterministically prunes unused tactic lines (`unused_tactic` / single-line removal probes) and optionally runs bounded LLM proof golfing.
6. **Stage 6 — Hardened Lean 4 Kernel Verification (`paper2lean/verifier.py`):**
   - Single-pass stateful Lean 4 lexer (`paper2lean/lean_syntax.py`) + strict positive allowlists for `Proofs/` imports, attributes, `set_option` directives, `Specs/` notation atoms, `lakefile.toml`, and official `leanprover/lean4` toolchains.
   - Two-phase clean rebuild pinning `Specs` `.olean`s, symlink/NTFS-junction protection, optional Linux `bwrap` sandboxing (`require_sandbox = true`), `lake comparator` + `lake check`, and native fallback via `leanchecker` + sequential `(loadExts := false)` transitive `Lean.importModules` kernel comparator.
7. **Stage 7 — Synchronized Reports, Companion LaTeX, & Golden Library Bundle (`paper2lean/exporter.py`):**
   - `blueprint.md` — Mermaid dependency DAG and per-node status/LOC index.
   - `AUDIT_REPORT.md` — assumptions, library hits, semantic findings, verification verdict, and proof minimization metrics.
   - `proof_companion.tex` — short, precise, standalone `pdflatex`-safe companion LaTeX document translating the verified Lean proof steps and dependency chain into a readable mathematical walkthrough.
   - **Golden Library & Palomar Bundle** (following [STANDARD.md](STANDARD.md), `formal-math-library/quantum-topology`, and Terence Tao's Palomar registry): `formalization.yaml`, `pinnacles/results.csv`, `pinnacles/axioms.csv`, `pinnacles/openly-stated-differences.csv`, `audit/known-faults.csv`, `audit/ballooning-scan.csv`, `audit/bridge-work-orders.csv`, `audit/decision_cards.json`, `english/readbacks.md`, and `docs/conventions.md`.

## Golden Library Toolkit & Governance (`STANDARD.md`, `toolkit/`)

Adopting the methodology from *"Tools for Building a Golden Library for All of Mathematics"* (Jordan & Anthropic, 2026) and its further readings (Buzzard, Hales, Tao, Avigad et al.):

- **Role Briefs (`toolkit/`):** [cataloger.md](toolkit/cataloger.md), [author.md](toolkit/author.md), [referee.md](toolkit/referee.md), [auditor.md](toolkit/auditor.md), [tribunal.md](toolkit/tribunal.md), and [cleanup.md](toolkit/cleanup.md).
- **Cataloger & Anti-Drift Faithfulness Scoring (`paper2lean/catalog.py`):** Clause decomposition, convention logging, degenerate-example detection (`Unit`/`Empty`/`True`), `0%–100%` faithfulness scores capped by `min` over upstream dependencies, post-audit spec digest tracking, and separate `proof_credited` gating.
- **Referee, Planted-Error Calibration, Blind Tribunal, & Decision Cards (`paper2lean/referee.py`):** Held-back test evaluation, planted-error mutation testing ("laser calibration") returning strict one-word `PASS`/`FAIL` verdicts to the Author, two-track Tribunal (automatic compiled refutation or blind 3-judge 2-of-3 semantic panel), and 4-option (+ `"Don't know / don't care"`) Decision Cards.
- **Cleanup Agents (`paper2lean/cleanup.py`):** **Balloonist** (`scan_ballooning`) catches oversized proofs and uncataloged inline definitions/lemmas; **Bridger** (`scan_overlapping_definitions`) flags overlapping notions and opens `comparison_owed` bridge-equivalence work orders.
- **Multi-Kernel Verification (`verification.extra_kernels`):** Cross-check compiled proofs with independent Lean 4 kernels (e.g., `lean4lean`, `nanoda_bin`, `leanchecker-paranoid`) alongside the primary Lean 4 kernel.
- **Conjecture Discipline:** Open conjectures (`is_conjecture = true`) are stated faithfully in `Specs/Challenge.lean` and skipped by the Prover so compute is not wasted attempting unproved conjectures.

## Quick Start

1. **Install (optional editable install, zero third-party runtime dependencies):**
   ```powershell
   pip install --no-deps -e .
   ```
2. **Copy and customize the configuration:**
   ```powershell
   copy config.example.toml config.toml
   ```
   For Mathlib projects, enable `use_mathlib = true` and list targeted `mathlib_imports` (e.g., `["Mathlib.Analysis.SpecialFunctions.Exp", "Mathlib.Tactic.Linarith"]`) for fast builds and verification.
3. **Optional MCP tools for coding-agent provers** (configured in `.mcp.json`):
   - `lean-lsp-mcp` (interactive Lean 4 LSP goals, diagnostics, hover, Loogle, LeanSearch)
   - `lean-explore` (cross-library semantic + BM25+ search)
4. **Run the sample paper end-to-end (autonomous mode):**
   ```powershell
   python -m paper2lean.cli run examples/sample_paper.tex --specs examples/sample_specs.json --out build/sample --mode autonomous
   ```
5. **Resume an interrupted or edited run:**
   ```powershell
   python -m paper2lean.cli run examples/sample_paper.tex --out build/sample --resume --mode autonomous
   ```
6. **Run Stage 6 verification standalone:**
   ```powershell
   python -m paper2lean.cli verify build/sample
   ```
7. **Build a fast namespace-aware BM25+ Mathlib / library index (`.json.gz`) for Stage 2 grounding:**
   ```powershell
   python -m paper2lean.cli index build/mathlib_ws/.lake/packages/mathlib --out build/mathlib_index.json.gz --name mathlib
   ```
   Then point `[retrieval] local_library_paths = ["mathlib=build/mathlib_index.json.gz"]` in `config.toml` so Stage 2 & Stage 3 ground declarations and auto-import exact `Mathlib.*` modules in milliseconds.
8. **Run the multi-field end-to-end benchmark harness (`benchmarks/manifest.json`):**
   ```powershell
   # Oracle-spec baseline across all 4 mathematical fields (Number Theory, Combinatorics, Algebra, Analysis):
   python -m paper2lean.cli benchmark benchmarks/manifest.json --out build/bench --mode oracle

   # Live LLM autoformalization + neural proving benchmark (with your own config.toml):
   python -m paper2lean.cli benchmark benchmarks/manifest.json --out build/bench_llm --mode auto --config config.toml
   ```
9. **Run the test suite (unit + real Lean 4 end-to-end tests):**
   ```powershell
   python -m unittest discover -s tests -v
   ```

## Docker & Linux `bwrap` Sandbox

For OS-level isolation (`require_sandbox = true` with Linux `bubblewrap` and Lean `v4.37.0-rc1` `lake comparator` / `lake check`), build and run the included non-root [`Dockerfile`](Dockerfile):

```bash
docker build -t paper2lean:latest .

# Run unit + real Lean 4 + bwrap E2E tests inside the container:
# (nested `bwrap` user namespaces inside Docker require unconfined seccomp/apparmor)
docker run --rm --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
  --entrypoint python3 paper2lean:latest \
  -m unittest discover -s tests -v

# Verify an untrusted workspace mounted into /work:
docker run --rm --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
  -v "$PWD/build/sample:/work" paper2lean:latest verify /work
```

- GitHub Actions CI (`.github/workflows/ci.yml`) runs both the cross-platform unit test matrix (`ubuntu-latest` & `windows-latest`, Python `3.11` & `3.13`) and a dedicated **`lean-bwrap-e2e`** job on `ubuntu-latest` executing `tests/test_lean_e2e.py` with real Lean `v4.37.0-rc1` and `require_sandbox = true`.
- On Windows (`require_sandbox = false`), Stage 6 falls back to Lean 4's native `leanchecker` + transitive `Lean.importModules` kernel comparator with process-tree timeout cleanup (`taskkill /F /T`).

## License
MIT — see [LICENSE](LICENSE).
