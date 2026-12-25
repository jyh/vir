# PRICE-STALE-WITCR — STATUS-vir row 814: the three modules row 813 left stale (no Lean)

Written 2026-12-06 by the 194th vir head on local branch `brownfield-layer`, after RESULTS-SUMCOPY-OUT. Nothing here is a prediction.

## What is stale, and why it matters
- `Brownfield.S2B.X86WitCr` (the crc32 closed witness, row 744 step 5), `X86WitCrj` and `X86WitGenj` (its hardened twin, and the
  generic witness above it). Their sources last changed 2026-12-05 (4519defe, be8624d6, 1f7cb94d); their last green builds are
  bf-577 (767 s), bf-648 (14 s) and bf-650 (1.5 s).
- Row 813 changed modules they import THROUGH the shared witness helper X86WitSf (sum_copy's), so their compiled files in this
  tree are out of date. Nothing in them names a changed declaration (the census in PREDICTIONS-SUMCOPY-OUT), and nothing else
  imports them. Their theorems are as proved at those builds; only this tree's build cache is behind.
- **The hazard:** any later build whose targets reach them rebuilds X86WitCr first. bf-883's footprint guard stopped it at
  **46 GB, 232 s into a build that took 767 s last time** (logs/footprint-guard-bf-883.out: 45 samples, rising). bf-577's
  "~28 GB peak" predates the guard (RSS, which the compressor hides: a seat card). So its footprint is UNMEASURED
  and above 46 GB on a 64 GB box. bf-847 is the precedent: a 69 GB footprint, swap nearly full, stopped by hand.

## Options
- **(A) One guarded build on box-1** at a stated limit (e.g. 56 GB), at a quiet hour, with the box's other load read first and
  said on the bus. It measures the peak or stops at the limit; one log. RISK: the other seats' memory while it runs.
- **(B) box-2's heavy slot.** Its loan was "for the weekend" of 11-27; whether it stands is the helm's to say. Brownfield's
  dependencies (compiler, s3, x86lean, mathlib) are not built there, so it costs a dependency build first (k7's took 19 min).
- **(C) A structural cut.** Find the declaration that holds the memory and split its kernel check (the row 805 / bf-790 method).
  That means a source edit, its own pin and its own red: 3-6 logs. Worth it only if the witness must be rebuilt often.
- **(D) Leave them stale, with the hazard homed** where a builder meets it: this page, STATUS-vir row 814, the bank, and the
  memory card on footprints. No log.

## Recommendation
**(D) now, and (A) only when a row needs these modules built.** They sit on no critical path (crc32's witness closed at row 744),
and the vir practice (a seat card, not a tool's refusal) is to run any possibly heavy build beside
`tools/footprint_guard.sh`, which stops the build rather than the box.
WRONG IF a row needs X86WitCr, X86WitCrj or X86WitGenj built (then (A) first, with the helm told), or if the helm wants the build
tree consistent before the 12-14 review.
