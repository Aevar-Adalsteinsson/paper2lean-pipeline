# Toolkit Role: The Tribunal (`paper2lean/referee.py`)

## Mission
Adjudicate requests to modify a frozen definition, theorem statement, or test on which downstream proofs or declarations already depend.

## Two-Track Ruling Procedure (Python API: `paper2lean.referee.Tribunal`)
1. **Track 1 — Compiled Refutation (Automatic Ruling):**
   - If the Author submits a kernel-checked Lean proof `_p2l_refutation` refuting the statement or a claimed property, `adjudicate_compiled_refutation` rules automatically (`decision = "REPLACE"`) and emits a `CRITICAL` `TRIBUNAL_COMPILED_REFUTATION` fault record; callers append the fault/decision card to `dag.known_faults` / `dag.decision_cards` so downstream dependents lose `finished` credit until re-verified.
2. **Track 2 — Blind Three-Judge Semantic Panel:**
   - When a dispute is semantic (e.g., reading a passage differently from the source), `adjudicate_semantic_panel` invokes three independent judges to compare the incumbent text and a freshly written replacement against the source passage, clause by clause.
   - **Strict blinding:** Options are randomized into unlabeled A/B slots. Judges never learn which text is the incumbent, who raised the flag, or whether any proofs depend on the outcome.
   - **2-of-3 majority decides (`REPLACE` vs `KEEP_INCUMBENT`).** Logged rulings stored in `dag.decision_cards` are exported permanently to `audit/decision_cards.json` and `AUDIT_REPORT.md`.
