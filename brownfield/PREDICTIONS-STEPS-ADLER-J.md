# PREDICTIONS-STEPS-ADLER-J: how soon adler32_z's HARDENED term returns (STATUS-vir row 1025)

Written 2026-12-20 by the 309th vir head, after PRICE-STEPS-ADLER-J.md and the checker StepsCheck2K (built bf-1300, bf-1301), and
before any line of the generator or of the instance. Every number below is read from `probes/steps2/adlerj_claims.out`
(adlerj_claims.py: row 996's adler_claims.py with six named changes, Y1 to Y6, made by a script in the seat's kit; run on
`logs/bf-1299.log`, the report `TERM hardened`; re-run byte-equal). None is worked out by hand.

## The controls on the model, run before this pin
- The same script on the PLAIN report of the same log (`adlerj_claims_plain.out`) gives row 996's committed `adler_claims.out` byte
  for byte, plus one line, AX6, which fails nowhere (the plain term has no let-block): the new reader (Y1), the FAULT leaf (Y2), the
  unknown test (Y3) and the rates read from the cycles (Y4) change nothing where the term is row 996's.
- Row 996's own script on bf-1219 still gives its committed output byte for byte.

## The claims (adlerj_claims.out)
- The table has row 996's shape: 31 labels, word 2 at label 0, word 5 elsewhere, words 5 and 7 at labels 18 and 19; the same
  boxes; the rates read from the cycles: 677 on len for the NMAX path (3,754,480 for 5,552 bytes, 676.24 a byte, rounded up),
  10,805 for an inner trip, 706 for the tail's 16-byte loop, 3,476 and 4,660 for the two one-byte loops.
- a at labels 1, 11, 19 and 27: 7,791 · 9,465 · 230,463 · 10,276 (row 996: 7,734 · 9,408 · 231,375 · 10,219); every other label's a
  is row 996's. The least start: label 0, a = 242,644, as row 996's.
- The model's positive control: the twin rules with let-blocks accept the table.

## Predictions
- **NJ1 (the checker).** StepsCheck2K's `labelsK2` accepts the 31 claims as written (no a raised), adler and len left as variables,
  by the kernel, at the first build that checks them. StepsCheck2K.lean is not edited (no diff from c559a6da).
- **NJ2 (the start).** `NS2.start2` gives `some (82, 0, ofInt len, ofInt len)`, as for the plain term (the main code's words are
  equal: adlerj_census.out).
- **NJ3 (the bound).** `adler32_x86j_steps`, on exactly the premises of `adler_x86j_reaches` (TotalAvj.lean; compared as text by
  premises_same.py with a near-miss control; none added): within **242,729 + 677 · len** steps of the x86 model the machine holds
  the Adler-32 of the buffer as its answer (242,729 = 82 + 242,644 + 3, row 996's start).
- **NJ4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **NJ5 (the closed call).** `adler32_x86j_steps_at`, by mk_closed_steps.py's route from ClosedAvj.lean's `adler_x86j_reaches_at`
  (namespace S2BXJ), green.
- **NJ6 (builds).** At most 4 builds from the first after this pin to the closed call, controls included.
- **NJ7 (controls, the model's lists; each a label-by-label evaluation in Lean so that a red names its labels).**
  AJX1 the inner rate 10,805 less 1 at labels 18 and 19 refuses [19]; AJX2 the rate 677 less 1 at labels 0, 6, 8 and 15 to 20 refuses
  [16, 17]; AJX4 without "a claim with no rate takes any word" refuses [10, 26]; AJX5 without the 32-bit forms refuses [19];
  **AJX6 StepsCheck2's own `refused2` on the same table refuses [1, 11, 18, 24, 27]**, the five labels with a let-block. (Row 996's
  AX3, the one-word checker, is not carried: StepsCheck refuses let-blocks too, which the model's AX3 does not model.)
- **NJ8 (the comparison, from the two theorems' constants).** The hardened bound exceeds the plain one by exactly 0 + 57 · len steps
  (242,729 - 242,729 and 677 - 620): what `--poison-join`'s byte tests cost adler32_z, as two proved bounds. On c-ares's count
  (row 1021) the same 57 per tested byte came out as 171 + 171 · Ln.
- **NJ9 (word level, from the printed prices).** On the 5,841 lengths the model computes, no exact price is over the bound (the
  largest difference is -5,190, at len 5,551); exact over bound 0.9414 at 5,552 bytes and 0.9936 at 21,552. Nothing is measured on
  machine code.

## The route
`probes/steps2/mk_avj_steps.py` (mk_av_steps.py with Avj's names, `hbyte`, the room 413 words and 2 frames, StepsCheck2K's
`labelsK2` and `cheap_mainK2`, and the controls above) writes X86AvjSteps.lean and X86AvjStepsCtl.lean; mk_closed_steps.py an
`adler-j` mode; premises_same.py an `adler-j` pair; RESULTS-STEPS-ADLER-J; a non-author read of the checker, the model and the
instance.

## What would show it wrong
A label refused by `labelsK2` (the model and the checker disagree: a let-block arm wrongly ported), a control red at other labels
than named, a premise added to NJ3, or an axiom beyond the three.

## Not claimed
A step is one instruction of the Lean model, not a time. Nothing is said of zlib's library function as clang compiles it.
