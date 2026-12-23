# PREDICTIONS-K2-FAULT: a control that reaches StepsCheck2K's FAULT arm (STATUS-vir row 1027)

Written 2026-12-20 by the 310th vir head, before any line of the generator or of the Lean file. Row 1025's non-author read, F5: no
control on adler32_z or crc32_z reaches `chkLet2`'s FAULT arm (the `negIdx2` short-circuit, the false side of a let-block's byte
test, the FAULT leaf's price check), because on both terms every FAULT path is cheaper than its label's call path. This row builds
the input those controls lack: a SYNTHETIC term whose let-block's FAULT path is the costly one.

Every number below is read from `probes/steps2/k2fault_model.out` (k2fault_model.py, re-run byte-equal, sha256/16 79d74bb99743b33a);
none is typed from a hand sum. The model is a Python transcription of `chkK2` and `chkLet2` over the forms the two terms use, with
StepsRun's `cost` (TimeSim.lean's `scost`/`ecost`, Frame.lean's `wid`). Its only check before this pin is a hand sum of kF that gave
the same four thresholds: the same reading of the cost table, so ONE method. The kernel is the second.

## The terms (Lean text by the model's `render`; the generator writes them from the same objects)
- **kF**: `.letE (.ite (.slice 0 1) (.ret (.imm [5])) (.letE (.ret (.imm [1, 2, 3])) (.load 0 (.imm [BitVec.ofInt 64 (-1)]) (.ret (.imm [0]))))) (.ret (.slice 0 1))`.
  On the words [top] the test is unknown, so both sides are checked. True side: return, then the continuation returns: 56 steps.
  False side: a nested `letE (ret …)` (to 58), then a load at the constant -1, a FAULT leaf (to 76).
- **kR**: `.letE (.letE (.ret (.imm [4])) (.store 0 (.imm [0]) (.slice 0 1) (.load 0 (.imm [0]) (.ret (.slice 0 1))))) (.ret (.slice 0 1))`.
  It walks chkLet2's nested `letE (ret …)`, store, non-FAULT load (index 0) and return arms, and the continuation: 119 steps.
- The claim is `a + 0 · x + 0 · y` on the full box, from the price 0, `Par2` ⟨1, 0, 1, [], false, false⟩.

## The mutants (copies of StepsCheck2K.lean's definitions, `negIdx2` to `refusedK2`, ONE counted change each, in `chkLet2` only)
- **MN** the short-circuit gone: `(negIdx2 (av2 (evalA2 ρ i) 0) ||` becomes `(false ||`.
- **MF** the byte test's false side unchecked: the ite arm's second `chkLet2 … c₂ … (refine2 false …)` conjunct is dropped.
- **MP** the load's price check gone: `decide (s + cost P.nt (.load off i c) ≤ low a rx ry B) &&` is dropped.

## Predictions
- **KF1 (the real checker, kF).** Over the claims [55, 56, 57, 58, 75, 76, 117, 118], `NS2K.chkK2` gives
  [F, F, F, F, F, T, T, T]: refused at 75 and accepted at 76, the FAULT price. 75 is refused by the FAULT leaf's price check alone
  (the true side needs 56, the nested letE 58).
- **KF2 (MN).** [F, F, F, F, F, F, F, T]: checked on past the load, the term needs 118; the verdicts at 76 and 117 move from T to F.
- **KF3 (MF).** [F, T, T, T, T, T, T, T]: only the true side, 56; the verdicts at 56 to 75 move from F to T.
- **KF4 (MP).** [F, F, F, T, T, T, T, T]: the false side needs only the nested letE's 58; the verdicts at 58 and 75 move from F to T.
- **KR1 (kR, every checker).** Over [118, 119]: [F, T] under the real checker and under MN, MF and MP alike (no mutant reaches a
  piece kR depends on: its load is at index 0, it has no test, its prices are all checked downstream).
- **K6 (one build).** probes/steps2/K2Fault.lean, written by probes/steps2/mk_k2_fault.py (which refuses an existing output and
  takes the terms and every list from k2fault_model.py), builds EXIT=0 at the FIRST build, 0 errors in both orders: the eight
  theorems `k2f_real`, `k2f_mn`, `k2f_mf`, `k2f_mp`, `k2r_real`, `k2r_mn`, `k2r_mf`, `k2r_mp`, each `by decide +kernel`.
  StepsCheck2K.lean is not edited (no diff from c559a6da's blob).
- **K7 (axioms).** At most propext, Classical.choice and Quot.sound for `k2f_real` and `k2r_real`; the lesser prediction: none.

## Why this is a control that can fail
The four kF lists are pairwise different, so no two of the four checkers agree on kF: a kernel that accepted every list, or a
copy that did not carry its change, would show as a failed theorem. The model can be wrong; then the kernel refuses at the
first build, and that is the finding.

## What it does not see
- A synthetic term only. It shows that each of the three pieces of the FAULT arm decides a verdict on SOME input; it does not make
  them bind on adler32_z or crc32_z, where no FAULT path is the costly one (F5 stands as a statement about those terms).
- Not reached: a call inside a let-block (refused), a nested let-block whose first part is not a return (refused), `case` (refused),
  a load at a word that is not a constant (`negIdx2` is false there, as at index 0), a `mop` inside a let-block (adler32_z's terms
  reach it), a box made empty by a test of a known word.
- kR's verdicts show the prices of its arms are summed; no mutant here removes one of those arms' checks.

## What would show it wrong
A list other than the predicted, a first build that is not EXIT=0, a change count other than 1, an axiom beyond the three.

## Addendum 1 (2026-12-20, the 311th head, STATUS-vir row 1028, before any line of the generator or the Lean file): MZ
Row 1027's read, F2: MN made the checker stricter only, so no control showed the short-circuit's TEST deciding a verdict in the
direction that matters, accepting too much. **MZ**: the real checker with `negIdx2`'s `c.toInt < 0` read as `c.toInt ≤ 0`, so a load
at the constant 0, which runs on, is taken for a FAULT leaf and the rest of its path is not checked. Every number below is read from
`probes/steps2/k2fault_mz.out` (k2fault_mz.py, which imports k2fault_model.py unchanged and swaps its `neg` for the MZ runs only;
re-run byte-equal, sha256/16 8d9e1ce8d3a35091; k2fault_model.out is unchanged, 79d74bb99743b33a).
- **MZ1 (kR).** Over [76, 77, 118, 119]: the real checker [F, F, F, T], MZ [F, T, T, T]. MZ accepts at 77 a term that needs 119:
  kR's load at index 0 ends its check (77 is the price up to and including that load).
- **MZ2 (kF).** Over [75, 76]: [F, T] under both (a load at -1 is a FAULT under either test).
- **MZ3 (one build).** probes/steps2/K2FaultMZ.lean, written by probes/steps2/mk_k2_mz.py (it refuses an existing output and takes
  every list from k2fault_mz.py, and kF, kR and kP as text from K2Fault.lean), builds EXIT=0 at the FIRST build, 0 errors in both
  orders: `k2f_real2`, `k2f_mz`, `k2r_real2`, `k2r_mz`, each `by decide +kernel`. The copy is StepsCheck2K.lean's definitions
  (negIdx2 to refusedK2) under `Brownfield.P1028MZ` with ONE counted change, in negIdx2, and `negIdx2_sound` removed (counted): it
  is false under MZ, and no definition uses it.
- **MZ4 (axioms).** At most propext, Classical.choice and Quot.sound for `k2r_real2` and `k2r_mz`.
What would show it wrong: another list, a first build that is not EXIT=0, a change count other than 1.
