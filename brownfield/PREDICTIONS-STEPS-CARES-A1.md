# PREDICTIONS-STEPS-CARES-A1: how soon agent A1's text of c-ares 1.11.0's count returns (STATUS-vir row 1022)

Written 2026-12-20 by the 308th vir head, after PRICE-STEPS-CARES-A1.md and before any line of the generator or of the instance.
Every number below is read from `probes/steps2/cares_a1_claims.out` (cares_a1_claims.py: row 1020's cares_claims.py with five named
changes, Z1 to Z5, made by a script in the seat kit; run on `logs/bf-1288.log`, re-run byte-equal). None is worked out by hand.

## The claims (cares_a1_claims.out)
- The hardened count's table shape on 10 labels: d = toNat (word 4 - word 2), label 0 `zi`, px = 5, rx = 0, d ≥ 2 at label 4 and
  d ≥ 1 at labels 5 and 6; rd = 2,011 at labels 0 to 8 (equal to the price page's), 0 at label 9.
- a, labels 0 to 9: 1,628 · 1,533 · 1,155 · 742 · 0 · 293 · 0 · 1,134 · 634 · 266. The price page's estimate (1,607 at label 0) was 21
  low. `START 38 0 1`; 20 of 20 paths pass.

## Predictions
- **KA1 (the checker).** StepsCheckK's `labelsK` accepts the 10 claims at the first build that checks them; no checker line edited.
- **KA2 (the start).** `startL` = `some (38, 0, 0)`.
- **KA3 (the bound).** `cares_count_a1_x86j_steps`, on exactly the premises of `cares_count_a1_x86j_value_reaches` (TotalKA1j.lean,
  compared as text; none added): within **1,669 + 2,011 · Ln** steps of the x86 model the machine holds the value the count returns
  (1,669 = 38 + 1,628 + 3).
- **KA4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **KA5 (the closed call).** `cares_count_a1_x86j_steps_at`, from ClosedKA1j.lean's `cares_count_a1_x86j_value_reaches_at`, green.
- **KA6 (builds).** At most 4 builds from the first after this pin to the closed call, controls included.
- **KA7 (controls).** KX1 (rd 2,010) refuses [6]; KX2 (label 0's a less 1) [0]; KX3 (`dload` off) [2, 3]: the model's lists.
- **KA8 (the comparison, from the proved constants).** The same rate as c-ares 1.11.0's hardened count (2,011: the loop is the same
  code), and a start 617 steps lower (2,286 - 1,669): the tail without the `*(p - 1)` test.

## Recorded, not predicted (C5)
88 word-level runs (row 1020's inputs): 74 return, 14 fault; the C model of A1's text agrees on all 88 by the returned value. On the
CVE's case A1 counts one more than 1.11.0 (`a\.`: 4 here, 3 there), in the run and in the C model alike. None over the bound; the
largest 0.762 of it; the least rate the runs need is 1,524.

## The route
`probes/steps2/mk_ka1j_steps.py` from mk_kj_steps.py by a script (KA1j's names, files and theorem; `kA1j_roomy`); X86KA1jSteps.lean
and its controls file; the closed call by an `a1` mode of mk_closed_steps.py; RESULTS-STEPS-CARES-A1.
