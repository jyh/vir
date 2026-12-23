# PREDICTIONS-STEPS-UNESC: how soon sudo's compiled fixed unescape loop returns (STATUS-vir row 1017)

Written 2026-12-20 by the 307th vir head, after PRICE-STEPS-UNESC.md (row 1016) and before any line of the generator or of the
instance. Every number below is read from `probes/steps2/unesc_claims.out` (the claims model of StepsCheckK, written by an
executor from the brief of row 1017 and run on `logs/bf-1270.log`; `unesc_claims_b.out` is the same on `logs/bf-1271.log`, at other
constants, with equal claims); none is worked out by hand. The table of claims (which words, which boxes) is the model's least
choice; the least `a` of each claim and the rate are derived from the prices the printer printed.

## The gap
`unesc_x86j_reaches` (S2B/TotalUj.lean) says that the compiled fixed loop reaches its answer after some number of x86 steps, and
gives no number. Rows 992, 996, 1009, 1010 and 1012 gave one for crc32_z, adler32_z, strlcpy and __dn_expand.

## The claims (unesc_claims.out; StepsCheckK's EntL: px, pi, pl, zi, a, rx, rd, box)
- One measure: d = toNat (word 11 - word 6), the from capability's length less from's index; label 0 `zi` (the index read as 0).
- rd = 19,187 at labels 0 to 17 (the least rate with a fixpoint, by binary search; equal to the price page's worst cycle per
  advance), 0 at label 18 (the return). rx = 0 everywhere (px = 1, a word the main code passes as a constant).
- a, labels 0 to 18: 22,028 · 21,301 · 19,656 · 18,115 · 16,047 · 13,921 · 11,750 · 9,546 · 7,297 · 0 · 5,007 · 2,850 · 2,850 ·
  10,099 · 2,973 · 7,819 · 4,828 · 3,854 · 1,130.
- Boxes FULL but d ≥ 1 at labels 9, 13, 15 and 16 (each reaches a call that advances the index with no load on its path; D-CALL
  needs the caller's d low end at least 1 there).
- The start: the main code reaches label 0 at a price of 90 with its word 1 (Lf) as the length word: `START 90 0 1`.

## Predictions
- **US1 (the checker).** StepsCheckK's `labelsK` accepts the 19 claims as they stand, evaluated by the kernel with size and k left
  variables, at the first build that checks them. No line of StepsCheckK.lean or StepsCheckL.lean is edited, and no rule is added.
- **US2 (the start).** `startL` over the main code is `some (90, 0, w)` with the length word at position 1, by the kernel.
- **US3 (the bound).** `unesc_x86j_steps`, on exactly the premises of `unesc_x86j_reaches` (compared as text by script; none
  added): within **22,121 + 19,187 · Lf** steps of the x86 model the machine holds the value the loop returns, Lf the from
  capability's length. 22,121 = 90 + 22,028 + 3: the word-level start plus label 0's claim, plus the 3 steps strlcpy's and dn's
  instances added between their word bound and their x86 bound (10,080 to 10,083; 73,057 to 73,060).
- **US4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **US5 (the closed call).** `unesc_x86j_steps_at`, by mk_closed_steps.py's route from ClosedUj.lean's `unesc_x86j_reaches_at`
  (the same closed arguments), green.
- **US6 (builds).** At most 10 builds from the first after this pin to the closed call, controls included (the price: 5 to 10).
- **US7 (controls, in Lean, each a kernel evaluation to `false`).** UX1: rd 19,186 at every label with rd > 0 (the model: no
  fixpoint; with the table's a, labels 12 and 16 fail). UX2: label 0's a less 1 (the model: label 0 fails at its call to 1).
  UX3: `dload` off (the model: labels 3, 7, 8 refused at D-CALL, label 12 at CHECK). Each turns `labelsK … = true` into `false`.

## Recorded, not predicted (the model's concrete runs, C5)
65 word-level runs at size 16, k 4 (52 with a backslash, 32 with a space, 43 with a byte 9 to 13, 56 with a NUL; 24 end in a
fault, 11 return NULL, 30 a pointer), the C function's own model agreeing on all 65: none over the bound; the largest total is
0.717 of it (236,032 of 329,110, Lf 16). At size 1000, k 1: 65 runs, largest 0.641.

## The route
1. `probes/steps2/mk_uj_steps.py`: mk_sv_steps.py's (row 1009) instance text with StepsCheckK's names (`labelsK`, `cheap_mainK`)
   and the claims read from unesc_claims.out; the top theorem's premises and the run's proof from unesc_x86j_reaches
   (TotalUj.lean) as mk_dn_steps.py takes dn_x86j_value_reaches's; writes `Brownfield/S2B/X86UjSteps.lean` and its controls file.
2. Builds, each judged by its `saltbuild EXIT` line; then RESULTS-STEPS-UNESC and a non-author read.
