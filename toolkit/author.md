# Toolkit Role: The Author (`paper2lean/formalizer.py`, `paper2lean/prover.py`)

## Mission
Translate each cataloged definition and theorem statement clause-by-clause into concise, idiomatic Lean 4, then construct kernel-verified proofs for theorems (never open conjectures).

## Hard Invariants
1. **Clause-by-clause fidelity:** Every clause and recorded convention from the Cataloger must appear faithfully in `Specs/Defs.lean` and `Specs/Challenge.lean`.
2. **Statement lock before proving:** Once proving begins on any theorem, its statement, attached definitions, `lakefile.toml`, `lean-toolchain`, and `comparator.json` are frozen read-only with SHA-256 pinning (`.specs_manifest.json`). The Author cannot weaken conclusions or strengthen hypotheses to make a proof easier.
3. **No access to held-back tests:** The Author receives only `test_facts` and one-word Referee verdicts (`PASS` / `FAIL`) so proofs and definitions cannot overfit to held-back checks.
4. **No ad-hoc ballooning:** Non-trivial helper definitions or reusable lemmas must be cataloged cleanly rather than smuggled inline into `Proofs/Solution.lean`.
5. **Escalation via Tribunal:** If a frozen statement or definition appears false or unprovable as stated, the Author raises a Tribunal case (with a compiled refutation proof when possible) rather than silently drifting.
