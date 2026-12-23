# PREDICTIONS-STEPS-CARES: how soon c-ares 1.11.0's compiled count returns (STATUS-vir row 1020)

Written 2026-12-20 by the 308th vir head, after PRICE-STEPS-CARES.md (row 1018) and before any line of the generator or of the
instance. Every number below is read from `probes/steps2/cares_claims.out` (the claims model of StepsCheckK, written by an executor
from the brief of row 1020 as a copy of row 1017's unesc_claims.py with its changes listed in its docstring, X1 to X13, and run on
`logs/bf-1280.log`; re-run by the seat, byte-equal); none is worked out by hand. The table of claims (which words, which boxes) is
the model's least choice; the least `a` of each claim and the rate are derived from the prices the printer printed.

## The gap
`cares_count_x86j_value_reaches` (S2B/TotalKj.lean) says that the compiled count reaches a state with the value it returns after
some number of x86 steps, and gives no number. The function writes no memory: the value is its whole answer.

## The claims (cares_claims.out; StepsCheckK's EntL: px, pi, pl, zi, a, rx, rd, box)
- One measure: d = toNat (word 4 - word 2), name's capability length less p's index; label 0 `zi` (the index read as 0).
- rd = 2,011 at labels 0 to 9 (the least rate with a fixpoint, by binary search; equal to the price page's worst cycle per
  advance), 0 at label 10 (the return). rx = 0 everywhere (px = 5, a word the main code passes as the constant 0).
- a, labels 0 to 10: 2,245 · 2,150 · 1,772 · 1,359 · 0 · 910 · 617 · 1,772 · 1,258 · 684 · 291. The price page's estimate ("near
  2,300" for the start) was 55 high at label 0.
- Boxes FULL but d ≥ 2 at label 4 and d ≥ 1 at labels 5 and 6 (each reaches a call that advances the index with no load on its
  path; D-CALL needs the caller's d low end there).
- The start: the main code reaches label 0 at a price of 38 with its word 1 (Ln) as the length word: `START 38 0 1`; startL's n0 is
  2 (MAIN names w100 and w101; the printer ran with 4 entry words, and lj = 1 is below both).

## Predictions
- **KS1 (the checker).** StepsCheckK's `labelsK` accepts the 11 claims as they stand, evaluated by the kernel, at the first build
  that checks them. No line of StepsCheckK.lean or StepsCheckL.lean is edited, and no rule is added.
- **KS2 (the start).** `startL` over the main code is `some (38, 0, w)` with the length word at position 1, by the kernel.
- **KS3 (the bound).** `cares_count_x86j_steps`, on exactly the premises of `cares_count_x86j_value_reaches` (compared as text by
  script; none added): within **2,286 + 2,011 · Ln** steps of the x86 model the machine holds the value the count returns, Ln
  name's capability length. 2,286 = 38 + 2,245 + 3: the word-level start plus label 0's claim, plus the 3 steps that the strlcpy,
  __dn_expand and unescape instances added between their word bound and their x86 bound (10,080 to 10,083; 73,057 to 73,060;
  22,118 to 22,121).
- **KS4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **KS5 (the closed call).** `cares_count_x86j_steps_at`, by mk_closed_steps.py's route from ClosedKj.lean's
  `cares_count_x86j_value_reaches_at` (the same closed arguments), green.
- **KS6 (builds).** At most 6 builds from the first after this pin to the closed call, controls included (the price: 3 to 6).
- **KS7 (controls, in Lean, each a kernel evaluation to `false`).** KX1: rd 2,010 at every label with rd > 0 (the model: no
  fixpoint; with the table's a, label 6 fails). KX2: label 0's a less 1 (the model: label 0 fails at its call to 1). KX3: `dload`
  off (the model: labels 2 and 3 refused at D-CALL). Each turns `labelsK … = true` into `false`, at exactly the labels named.

## Recorded, not predicted (the model's concrete runs, C5)
88 word-level runs over byte strings for name (62 with a backslash, 53 with a dot, 12 with no NUL in the region, 8 ending in an
escaped dot, the CVE's case, 3 with a cell outside 0..255): 74 return, 14 fault; the C function's own model agrees on all 88, by
the returned value (each escaped-dot case returns the same under-count in both, e.g. `a\.` 3). None over the bound; the largest
total is 0.764 of it (64,763 of 84,734, Ln 41). The least rate the runs themselves need is 1,524: no input repeats the worst cycle.

## The route
1. `probes/steps2/mk_kj_steps.py`: mk_uj_steps.py's (row 1017) text with this term's names, the claims read from
   cares_claims.out, n0 2, and the top theorem's premises and the run's proof from cares_count_x86j_value_reaches (TotalKj.lean);
   writes `Brownfield/S2B/X86KjSteps.lean` and its controls file; the header says "returns its value".
2. Builds, each judged by its `saltbuild EXIT` line; the closed call; then RESULTS-STEPS-CARES and a non-author read.
