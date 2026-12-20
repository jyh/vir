# RESULTS-K2-FAULT: a control that reaches StepsCheck2K's FAULT arm (STATUS-vir row 1027)

Written 2026-12-20 by the 310th vir head. Predictions: PREDICTIONS-K2-FAULT.md, pinned at cab1922b before any line of the generator
or of the Lean file. One build: **bf-1311, EXIT=0 at the first build, 0 errors in both orders** (audit of probes/steps2/K2Fault.lean,
its sha256/16 8e332bbcc2456f22 in the log's header equal to the committed file's; footprint at most 0.25 GB). The file is
mk_k2_fault.py's output, re-run byte-equal after the build. StepsCheck2K.lean is not edited (its blob is c559a6da's, 191108a9).

## What was shown, by the kernel
Each theorem is `by decide +kernel`: one checker's verdicts on one term over the claims at and one below every threshold
(claim `a + 0 · x + 0 · y`, the full box, the words [top], from the price 0). Lists from k2fault_model.out; T accepts, F refuses.

| term, claims | real (`NS2K.chkK2`) | MN: no `negIdx2` short-circuit | MF: false side unchecked | MP: no load price check |
|---|---|---|---|---|
| kF, [55, 56, 57, 58, 75, 76, 117, 118] | F F F F F T T T (`k2f_real`) | F F F F F F F T (`k2f_mn`) | F T T T T T T T (`k2f_mf`) | F F F T T T T T (`k2f_mp`) |
| kR, [118, 119] | F T (`k2r_real`) | F T (`k2r_mn`) | F T (`k2r_mf`) | F T (`k2r_mp`) |

- On kF the real checker accepts from 76, the FAULT leaf's price, and refuses at 75 because of that leaf's price check alone: MP,
  which drops only that check, accepts 75. MN checks on past the load at -1 and needs 118; at 76 and 117 its verdict moves to F. MF
  never checks the false side and accepts from 56, the true side's price; at 56 to 75 its verdict moves to T. So each of the three
  pieces of the arm decides a verdict on this input, and each mutant moves it in the predicted direction at the predicted claims.
- On kR, which walks the arm's nested `letE (ret …)`, store, non-FAULT load and return arms, every checker accepts from 119 and no
  mutant moves a verdict: the load is at index 0, so `negIdx2` is false there; kR has no test; its prices are summed through each arm.
- The four kF lists are pairwise different, so no theorem here could hold for every checker at once.

## Predictions scored
| id | prediction | outcome |
|---|---|---|
| KF1 | real on kF: F F F F F T T T | **HOLDS** (`k2f_real`) |
| KF2 | MN on kF: F F F F F F F T | **HOLDS** (`k2f_mn`) |
| KF3 | MF on kF: F T T T T T T T | **HOLDS** (`k2f_mf`) |
| KF4 | MP on kF: F F F T T T T T | **HOLDS** (`k2f_mp`) |
| KR1 | kR: F T under all four | **HOLDS** (`k2r_real`, `k2r_mn`, `k2r_mf`, `k2r_mp`) |
| K6 | one build, EXIT=0 at the first, 0 errors both orders, eight theorems, StepsCheck2K.lean unedited | **HOLDS** (bf-1311) |
| K7 | at most the three axioms; the lesser prediction: none | **HOLDS; the lesser prediction FAILS**: `k2f_real` and `k2r_real` depend on `[propext]` |

7 of 7 hold; K7's lesser half is false. Where propext enters is not traced: the proof is `decide +kernel`, so it comes through a
constant the evaluated terms reach, not through the evaluation.

## The mutants (diffs read after generation, each against StepsCheck2K.lean's definitions)
- MN (`Brownfield.P1027MN`): one line, `(negIdx2 (av2 (evalA2 ρ i) 0) ||` → `(false ||`.
- MF (`Brownfield.P1027MF`): two lines → one, the ite arm's `chkLet2 … c₂ ρ (refine2 false …) …` conjunct removed.
- MP (`Brownfield.P1027MP`): one line, `(decide (s + cost P.nt (.load off i c) ≤ low a rx ry B) &&` → `(`.
The generator counts each change (1, or it refuses) and refuses a copy that is not shorter than the original.

## Limits
- A synthetic term. The arm's three pieces decide verdicts on kF; on adler32_z and crc32_z no FAULT path is the costly one, so there
  the gap in reach that row 1025's read (F5) named stands as a statement about those terms (RESULTS-STEPS-ADLER-J, -CRC32-J).
- Not reached: a call inside a let-block, a nested let-block whose first part is not a return, `case` (each refused), a load at a
  word that is not a constant, a `mop` inside a let-block (adler32_z's terms reach it), a box made empty by a test of a known word.
- kR shows its arms' prices are summed; no mutant here removes one of those arms' own price checks, and a removed check before the
  last one would be caught by the later checks on the same running price.
- The model (k2fault_model.py) is a transcription of the checker over five forms; it is checked by these eight theorems and by
  nothing else.
