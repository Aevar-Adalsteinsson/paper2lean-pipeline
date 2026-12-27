# Toolkit Role: The Tribunal (`paper2lean/referee.py`)

## Mission
Adjudicate requests to modify a frozen definition, theorem statement, or test on which downstream proofs or declarations already depend.

## Two-Track Ruling Procedure
1. **Track 1 — Compiled Refutation (Automatic Ruling):**
   - If the Author submits a kernel-checked Lean proof refuting the statement or a test (e.g., proving `False` from the hypotheses or refuting a claimed identity), the fault is ruled **automatically** (`AUTOMATIC_REPAIR`) and downstream dependents are marked draft/needs-attention until re-verified.
2. **Track 2 — Blind Three-Judge Semantic Panel:**
   - When a dispute is semantic (e.g., reading a passage differently from the source), three independent judges compare the incumbent text and a freshly written replacement against the source passage, clause by clause.
   - **Strict blinding:** Options are randomized into unlabeled A/B slots. Judges never learn which text is the incumbent, who raised the flag, or whether any proofs depend on the outcome.
   - **2-of-3 majority decides.** Every ruling is logged permanently in `audit/decision_cards.json` and `AUDIT_REPORT.md`.
