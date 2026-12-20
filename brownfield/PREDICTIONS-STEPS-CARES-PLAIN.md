# PREDICTIONS-STEPS-CARES-PLAIN: how soon the PLAIN translation of c-ares 1.11.0's count returns (STATUS-vir row 1021)

Written 2026-12-20 by the 308th vir head, after PRICE-STEPS-CARES-PLAIN.md and before any line of the generator or of the instance.
Every number below is read from `probes/steps2/cares_plain_claims.out` (cares_plain_claims.py: row 1020's cares_claims.py with six
named changes, Y1 to Y6, made by a script in the seat kit; run on `logs/bf-1284.log`, re-run byte-equal; the hardened model re-run
on bf-1280 is byte-equal to its committed output). None is worked out by hand.

## The claims (cares_plain_claims.out)
- The same table shape as the hardened term's (row 1020): one measure d = toNat (word 4 - word 2), label 0 `zi`, px = 5 (a constant
  0 in MAIN), rx = 0, boxes FULL but d ≥ 2 at label 4 and d ≥ 1 at labels 5 and 6.
- rd = 1,840 at labels 0 to 9 (the least with a fixpoint; equal to the price page's), 0 at label 10.
- a, labels 0 to 10: 2,074 · 1,979 · 1,658 · 1,302 · 0 · 910 · 617 · 1,658 · 1,201 · 684 · 291. Each of labels 0 to 3, 7 and 8 is
  below the hardened table's by 57 per tested load on its way out (label 0: 171).
- `START 38 0 1`; 18 of 18 paths pass.

## Predictions
- **KP1 (the checker).** StepsCheckK's `labelsK` accepts the 11 claims, at the first build that checks them; no checker line edited.
- **KP2 (the start).** `startL` = `some (38, 0, 0)`.
- **KP3 (the bound).** `cares_count_x86_steps`, on exactly the premises of `cares_count_x86_value_reaches` (TotalKv.lean, compared as
  text; none added): within **2,115 + 1,840 · Ln** steps of the x86 model the machine holds the value the count returns
  (2,115 = 38 + 2,074 + 3, as KS3's 2,286 = 38 + 2,245 + 3).
- **KP4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **KP5 (the closed call).** `cares_count_x86_steps_at`, by mk_closed_steps.py's route from ClosedKv.lean's
  `cares_count_x86_value_reaches_at`, green.
- **KP6 (builds).** At most 4 builds from the first after this pin to the closed call, controls included.
- **KP7 (controls).** KX1 (rd 1,839) refuses [6]; KX2 (label 0's a less 1) [0]; KX3 (`dload` off) [2, 3]: the model's lists.
- **KP8 (the comparison, from the two theorems' constants).** The hardened bound exceeds the plain one by exactly 171 + 171 · Ln
  steps (2,286 - 2,115 and 2,011 - 1,840): what `--poison-join`'s byte tests cost this function, as two proved bounds.

## Recorded, not predicted (C5)
88 word-level runs (the same inputs as row 1020's): 76 return, 12 fault (the plain term reads a cell outside 0..255 by its low 8
bits, so 2 inputs that fault in the hardened term return here); the C model without the byte test agrees on 88 of 88 by the
returned value, the CVE's 8 among them; none over the bound, the largest 0.774 of it; the least rate the runs need is 1,413.
C4 (the FAULT leaves walked on) has nothing to walk on: no FAULT leaf.

## The route
`probes/steps2/mk_kv_steps.py`: mk_kj_steps.py with Kv's names; X86KvSteps.lean and its controls file; then the closed call by a
`cares-plain` mode of mk_closed_steps.py; RESULTS-STEPS-CARES-PLAIN; the read of row 1020 covers the route, and this row is read
with its own.
