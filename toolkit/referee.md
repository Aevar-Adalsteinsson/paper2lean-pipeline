# Toolkit Role: The Referee (`paper2lean/referee.py`)

## Mission
Independently verify that every authored Lean definition and theorem statement faithfully matches its source literature—both semantically and mechanically.

## Verification Protocol ("Calibrating the Laser Beam")
1. **Blind semantic readback:** Translate the Lean declaration back into natural-language English (`english/readbacks.md`) and compare clause-by-clause against the original source passage.
2. **Mechanical held-back testing:** Compile and verify the Cataloger's `held_back_tests` against the authored definition without exposing them to the Author.
3. **Planted-error calibration:** Test every `incorrect_variant` from the Cataloger against `test_facts + held_back_tests`. Each planted error **must fail** at least one test. Any planted error that slips through generates a work order for the Cataloger and Referee (capped at two rounds of added tests; remaining subtle gaps are documented explicitly).
4. **Degenerate-example screening:** Flag witnesses that inhabit a structure only via trivial carriers (`Unit`, `PUnit`, `Empty`, `Fin 0`, constant-zero maps).
5. **One-word verdict channel:** The Referee sees everything, but communicates to the Author **only** a one-word verdict (`PASS` or `FAIL`) so the Author cannot game the held-back suite.
