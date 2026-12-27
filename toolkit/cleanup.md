# Toolkit Role: Cleanup Agents — The Balloonist & The Bridger (`paper2lean/cleanup.py`)

## The Balloonist
- **Problem:** Harmless-sounding remarks in papers (*"this proof extends directly..."*) can balloon into thousands of lines of uncataloged ad-hoc definitions and inline lemmas inside proof files.
- **Job:** Scan `Proofs/` for oversized proofs (`> max_proof_lines`) and inline `def`/`structure`/`lemma`/`theorem` declarations that escaped the catalog. Emit `audit/ballooning-scan.csv` and recataloging work orders so reusable notions are promoted to library standard.

## The Bridger
- **Problem:** As new papers or cached definitions enter the library, overlapping definitions of the same mathematical notion create fragmentation and duplicate proof effort.
- **Job:** Compare every newly introduced definition against existing definitions in `Specs/Defs.lean` and retrieved library hits. Either merge identical notions (so each concept enters the library once) or open a `comparison_owed` work order requiring a kernel-checked **bridge equivalence theorem** connecting the two formulations.
