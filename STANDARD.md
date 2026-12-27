# Golden Library Formalization Standard

This standard codifies the quality, auditing, and trust bar for formalizations produced by `paper2lean-pipeline`, adopting the practices from *"Tools for Building a Golden Library for All of Mathematics"* (David Jordan & Anthropic, 2026), `formal-math-library/quantum-topology/STANDARD.md`, Kevin Buzzard's four verification questions, Thomas Hales' multi-kernel reliability guidance, and Terence Tao's Palomar registry.

## 1. The Finished List Criteria

A formalized theorem or pinnacle qualifies as **finished** (`proof_credited = true`) only when **all** of the following hold on a clean build of the workspace:

1. **Statement Fidelity:** Every definition and statement is decomposed into clauses, compared against its source via independent Lean-to-English readback, and passes its cataloged public + held-back tests.
2. **Theorem, Not Open Conjecture:** Open conjectures (`is_conjecture = true`) are stated cleanly without attempting proofs and are never placed on the finished-theorem list.
3. **Zero Standing Serious Faults:** No `critical`, `major`, or unaddressed `comparison_owed` fault stands on the declaration or any upstream definition/lemma it depends on.
4. **No Unaudited Post-Audit Drift:** No declaration or upstream dependency has been modified since its last recorded audit (`spec_sha256_at_audit` matches current frozen spec digest).
5. **Clean Kernel & Axiom Verification:** The workspace builds cleanly from source with zero `sorry`, passes `lake comparator` / native transitive `Lean.importModules` verification + `leanchecker` (and any configured `extra_kernels`), and depends only on Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

Every other result is placed on the **needs-attention** list with an explicit reason and remediation work order.

## 2. Fault Severity Classes

| Severity | Meaning | Impact on Finished List |
| --- | --- | --- |
| `critical` | Declaration says something other than its source and empties or fundamentally alters a main result (e.g., vacuous hypotheses, uninhabitable structure, kernel bypass). | Blocks finished status for this node and all dependents. |
| `major` | Declaration differs from its source in a way that changes what is proved (e.g., dropped hypothesis, altered sign/convention, silently narrowed claim). | Blocks finished status for this node and all dependents. |
| `comparison_owed` | Notion is defined by a characterization/formula where the source defines it otherwise, or overlaps another library definition without a proved bridge equivalence theorem. | Blocks finished status until a bridge theorem is proved. |
| `minor` | Harmless convention, weak/degenerate example, minor docstring overclaim, or cosmetic bloat that does not alter mathematical truth. | Recorded transparently in `audit/known-faults.csv`. |

## 3. Openly Stated Differences

A narrower or deliberately widened statement is **never** silently passed off under the name of the source result. Any intentional difference from the source literature must be recorded in `catalog.openly_stated_differences` and exported to `pinnacles/openly-stated-differences.csv` and `formalization.yaml`.

## 4. Faithfulness Score & Separate Proof Credit

Each definition and statement maintains a `0%–100%` faithfulness score combining:
- percentage of public and held-back tests proved (`40%`),
- percentage of planted incorrect variants caught by tests (`35%`), and
- independent semantic readback agreement (`25%`),

**capped by `min` over all upstream dependencies** so a weak or faulty definition immediately caps every theorem resting on it. Proofs may be developed in parallel, but proof credit is granted only once both kernel verification and upstream statement fidelity pass.

## 5. Multi-Kernel & Sandboxed Verification

- Untrusted Lean code must be built inside an OS sandbox (`require_sandbox = true` on Linux `bwrap` or an isolated container).
- High-assurance releases should cross-check compiled environments with independent Lean 4 kernels configured via `verification.extra_kernels` (e.g., `lean4lean`, `nanoda_bin`, `leanchecker-paranoid`) and publish a Palomar-compatible `formalization.yaml` disclosure manifest.
