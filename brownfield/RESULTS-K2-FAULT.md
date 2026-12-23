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
- The four kF lists are pairwise different, so on kF no two of the four checkers agree. (*Corrected after the read's F1. This
  said "no theorem here could hold for every checker at once", which is false for kR, whose four lists are equal. The pin's
  "a kernel that accepted every list … would show as a failed theorem" is false too. A kernel that accepted every list would
  pass every theorem here, and nothing in this file would show it. Taking the kernel as sound, the different lists show only
  that the four checkers compute different values on kF. A copy that did not carry its change would fail, as the pin says.*)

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
- kR shows that its arms' prices are summed. No mutant here removes one of those arms' own price checks. A removed check before
  the last one is caught by the later checks on the same running price, except where a later step can only get cheaper.
  (*Reworded after the read's F4. The reader's random test of 30,000 terms, not a proof, found only two let-block price checks
  that ever decide a verdict: the FAULT leaf's, and a test's on a known word that is neither 0 nor 1.*)
- `negIdx2` is tested in ONE direction only (the read's F2). MN makes the checker stricter. No mutant makes `negIdx2` true where
  it must be false, i.e. accepting too much. In the reader's transcription a mutant `c.toInt ≤ 0` would move kR's least claim
  from 119 to 77, at kR's load at index 0. It is not built. [Built by row 1028, the addendum below: MZ accepts kR at 77.]
- The controls see prices only (the read's F3). With rx = ry = 0 and the only test on an unknown word, no box effect and no
  pushed or returned word can move a verdict, and a let-block test's true side never decides one.
- The model (k2fault_model.py) is a transcription of the checker over five forms. These eight theorems check it, and nothing else
  does. The file holds 11 theorems: the eight by `decide +kernel`, and three copies of `negIdx2_sound` in the mutant namespaces.
  "Accepts from N" rests on each checker being monotone in the claim. That holds by reading the code, not by the kernel (the
  read's F5).

## The non-author read
A fresh subagent, briefed cold, read cab1922b..2969013c and ran no Lean. **HOLDS WITH CORRECTIONS**: six findings, F1 to F3
LOW and F4 to F6 NOTE, none on a theorem or a list.
- It derived the thresholds by hand and by its own transcription of the Lean (76 / 118 / 56 / 58; 119), and all ten lists match.
- It diffed the three mutants against the definitions: each is one change, the one the pin names.
- It re-ran the model and the generator byte-equal, and the generator's count guard refused all three planted inputs.
- It read the log: EXIT=0, 0 errors both ways, and the header sha equals the file's.
Taken: F1, F2, F3, F4 and F5 above. F6: the colon-order error count has no positive control in this log, but a case-insensitive
"error" count is also 0. Left for Lean, and not done: where propext enters, the `c.toInt ≤ 0` mutant on kR, and a false list
to show the kernel refuses one. The read itself is in the seat's private record.

## Addendum: row 1028, MZ, the accept-too-much direction (2026-12-20, the 311th head)
Scored against PREDICTIONS-K2-FAULT addendum 1, pinned at 48a8ff5c before the generator existed. **MZ1 to MZ4 HOLD.**
probes/steps2/K2FaultMZ.lean (mk_k2_mz.py) builds EXIT=0 at its FIRST build (bf-1330), with 0 errors in both orders and 0
case-insensitive "error" lines. The header's file sha256/16 (5931c488c0b24405) is the file's.
- MZ is StepsCheck2K's definitions with negIdx2's `c.toInt < 0` read as `c.toInt ≤ 0`. A diff against StepsCheck2K.lean shows that
  one line and the removed `negIdx2_sound`, which is false under MZ and unused by any definition.
- kR over [76, 77, 118, 119]: the real checker [F, F, F, T] (`k2r_real2`), MZ [F, T, T, T] (`k2r_mz`). MZ takes kR's load at
  index 0 for a FAULT leaf and accepts at 77, the price through that load, a term that needs 119. The short-circuit's TEST now
  decides a verdict in the direction that matters. kF over [75, 76]: [F, T] under both (its load is at -1).
- Axioms: `k2r_real2` and `k2r_mz` on [propext] only.
Not done: where propext enters `k2f_real`. [Row 1031 below.]

## Addendum: row 1031, where propext enters (2026-12-20, the 311th head; no prediction pinned, a measurement)
probes/steps2/K2Propext.lean (mk_k2_propext.py: `k2f_real` and `k2r_real` copied as text from K2Fault.lean) walks, breadth first,
every constant reachable from each theorem's type and value, the way `#print axioms` does. It names each constant whose OWN type or
value names `propext` (bf-1331, EXIT=0). Controls: from `propext`, 0. From `Classical.em`, 6, Classical.em itself first.
- `k2f_real`: 2,841 queue entries, 27 constants. The nearest is `Int.toNat_lt` (depth 4), reached from `BitVec.ofInt._proof_1`,
  the proof inside `BitVec.ofInt` that kF's load index `BitVec.ofInt 64 (-1)` evaluates.
- `k2r_real`: 2,757 queue entries, 27 constants. The nearest is `eq_true` (depth 7, from `eq_self`); `BitVec.ofInt._proof_1`'s
  `Int.toNat_lt` is at depth 11, with `Nat.div_lt_self`'s `eq_false` and `and_self`.
The nearest entries are core Lean proofs inside definitions the evaluation reaches (BitVec.ofInt's bound, Nat division). The
probe prints only the first 12 of each walk's 27, all of them Lean core's. The other 15 are not printed, so this does not show
that no constant of the checker names propext.
