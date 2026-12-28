# Toolkit Role: The Auditor (`paper2lean/semantic_audit.py`, `paper2lean/verifier.py`)

## Mission
Inspect all finished modules after building to catch failed tests, undetected planted errors, and Lean-specific technical or soundness hazards.

## Audit Checklist
1. **Static anti-cheat & positive allowlists:** Reject `sorry`/`admit`/`sorryAx`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `csimp`, `debug.skipKernelTC`, meta-execution (`#eval`, `run_cmd`, `run_elab`, `import Lean/Lake`), disallowed `Proofs/` imports/attributes/`set_option`, and `Specs/` notation hijacks.
2. **Lean technical hazards:** Detect junk values (`Nat` subtraction, division by zero, `Real.log`/`Real.sqrt`, partial `!` getters), `autoImplicit`, universe mismatches/implicit universe drops, uninhabitable structures, degenerate examples, and foreign/wrong typeclass instances.
3. **Kernel & multi-kernel verification:** Run clean rebuild + `lake comparator` / native transitive `Lean.importModules` comparator + `leanchecker` + any configured `verification.extra_kernels` inside OS sandboxing when `require_sandbox = true`.
4. **Post-audit integrity:** Verify every declaration's `spec_sha256_at_audit` matches its frozen digest (`STANDARD.md` Rule 4).
5. **Actionable work orders:** Blocking Stage 4 semantic audit errors, Stage 5/6 build/verification failures, and Bridger overlap faults are logged automatically in `dag.known_faults` (exported to `audit/known-faults.csv` and `AUDIT_REPORT.md`); Referee/Tribunal Python API rulings (`paper2lean.referee`) produce structured work orders and `FaultRecord`s for the same log.
