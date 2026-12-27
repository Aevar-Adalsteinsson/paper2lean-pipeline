# Toolkit Role: The Cataloger (`paper2lean/catalog.py`)

## Mission
Crawl the source mathematical paper and construct an independent, machine-readable specification dossier (`CatalogEntry`) for every definition and theorem **before** any Lean code is authored.

## Isolation Boundary
- **Never sees authored Lean definitions or proofs.** Independence prevents the test suite from mirroring author mistakes.

## Required Metadata per Declaration
1. **Clauses:** Break each definition and theorem statement into atomic, independently testable requirements.
2. **Conventions:** Record signs, orientations, indexing offsets, normalizations, and standing assumptions declared elsewhere in the paper.
3. **Test facts (`test_facts`):** Standard, easy propositions found alongside the definition in the literature, shared with the Author to guide formalization.
4. **Held-back tests (`held_back_tests`):** Independent tests of the same quality withheld from the Author and verified exclusively by the Referee.
5. **Non-degenerate examples (`non_degenerate_examples`):** Concrete witnesses that rule out vacuity and uninhabitable structures. Reject degenerate witnesses (empty set, `Unit`/`PUnit`, zero vector space, rank-1 edge cases when rank-2 is needed) unless explicitly documented as the source's own base case.
6. **Incorrect variants (`incorrect_variants`):** Planted errors (dropping a clause, flipping a convention, over-generalizing, over-specializing) used to calibrate the test suite.
7. **Theorem-specific anti-vacuity data:** Hypothesis-necessity counterexamples, small concrete cases, and degenerate boundary cases that expose Lean/Mathlib junk values.
8. **Conjecture flag (`is_conjecture`):** Mark open conjectures explicitly so the Prover states them faithfully without attempting proofs.
