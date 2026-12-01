# STATUS-vir row 530: adler32_z's memory-safety triple — scored as the builds land (PREDICTIONS-ADLER-TRIPLE AD1–AD7)

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. The predictions (a188e27) precede T's term in the tree
(d9b16fb) and every proof file. The writer is also the builder. **A non-author read is OWED.**

**The result (the addenda run in build order; the scores are at the end):** `adler_safe`, zlib adler32_z memory-safe at L2 for
every adler and every cell contents, over T's unmodified 31-block term (bf-101, standard three axioms), and `adler_refuted` one
cell short (bf-102, its stick pinned by bf-103). AD1-AD7 HOLD. 276 proof lines plus 41 generic stepper lines; 11 builds.

## bf-093: the probe (attempts/AdlerProbe.lean, not a result), EXIT=1 as a probe may be
- **AD1's facts all pass.** The chain fact `tl_adler_body = chain 0 (splitN 64 …).1 (splitN 64 …).2` closes by `rfl` at the default
  limits, the block list's length is 30 by `rfl`, and the fix atom's closedness lemma closes by `Atom.subst_wfB … rfl`.
  TL_adler.lean itself built in 6.0 s.
- **Route (R) works:** `mopR rfl rfl` steps block 0's four layer ops on SYMBOLIC values (adler and len free). The traced goal holds
  clean values, such as `Cmp.eq.ap l 1#Width.w64.n`, with no casts left. The branch closer then left only `1#64 = 1#Width.w64.n`,
  a width that `Width.n` in the simp set reduces.
- Route (S) (a value computed by `simp` through `asBits_self`) fails: `simp` cannot assign `c`. It is dropped.
- **Read from T's term at the same time: blocks 1, 3 and 12 branch on adler's or sum2's VALUE** (`65521 ≤ adler`, the MOD
  steps). For value-free safety no context fact decides them, so the stepper must step BOTH arms of such a branch.

## The stepper additions, before bf-094 (AD2)
Stepper.lean goes from 141 to 164 lines (+23):
- `ld1`: a one-region load, from `ldR` with an empty left part.
- `ite_both`: a branch whose arms are both safe is safe, whichever way it goes.
- `vomega`: `omega` or `bv_omega`, after `Bin.ap`, `Cmp.ap` and `Width.n` are unfolded.
- vstep gains `mopR rfl rfl` and `ld1`. Its branch closer adds `Cmp.ap` and `Width.n` and closes by `vomega`.
- An UNDECIDED branch now SPLITS by `ite_both` (the second-to-last alternative) instead of stopping vrun. vrun steps every open
  goal (`any_goals`).

**Predicted (blind), bf-094 (attempts/StepperAdlerRed.lean, which imports Stepper and GreenStep):**
- Stepper.lean builds with 0 errors.
- GreenStep.lean rebuilds GREEN on the changed stepper, a regression check: its branches are all decided, so ite_both never fires.
- In StepperAdlerRed.lean the three controls (:16, :26, :36) are green, and there are exactly 3 errors, one in each red example:
  - :21, urem by 0: no rule applies;
  - :31, a load one cell past the region: no rule applies;
  - :41, an undecided branch: it splits, and the faulting arm stays as an unsolved goal.
**Scored (bf-094 EXIT=1): FALSIFIED, 4 errors, not 3.** Stepper.lean built (3.1 s), and GreenStep.lean rebuilt GREEN (1.9 s),
so the regression check holds. The three reds failed exactly where predicted:
- :23 and :33, each with `vstep: no in-block rule applies`;
- :42, the faulting arm as an unsolved goal.

**But control (3) failed too, at :37.** Its unsolved goal is the `stuck0` arm. So the closer did NOT decide
`Cmp.ult.ap x 3#64` from `hx : x.toNat < 3`, and the branch split. `BitVec.ult` stays folded after the closer's `simp`, so
neither `omega` nor `bv_omega` meets a `toNat` comparison. The red at :42 still holds (an undecided branch splits, and a
faulting arm stays open). But a decided `bits` branch must take its one arm, and this one did not.

## Addendum 1: the closer unfolds `BitVec.ult`/`BitVec.ule`, and the reds are re-driven (bf-095)
vstep's two branch closers add `BitVec.ult, BitVec.ule` to their `simp` set (one sed line, the same in both). Nothing else
changes.
**Predicted (blind), bf-095 (the unchanged attempts/StepperAdlerRed.lean):** GreenStep green again; the three controls green;
exactly 3 errors, at :23, :33 and :42 (as in bf-094), and none at :37.
**Scored (bf-095 EXIT=1): Add. 1 HOLDS.** Exactly 3 errors, at :23, :33 and :42. Control (3) at :37 is green, so a decided `bits`
branch takes its one arm. GreenStep rebuilt green (1.8 s). **AD2 HOLDS after one fix:** the three additions are generic, +23
lines (≤ 60), and each new alternative's red fails where its side condition is false, beside a green control.

## The proof's builds (GreenAdler.lean, bottom-up, one lemma per block entry)
- **bf-096 EXIT=0 (4.7 s), stage 1 green on its first build:** blocks 1-5, 12-14 and 28-30.
  - The len==1 path's load, by `ld1`.
  - The three VALUE branches (`65521 ≤ adler` and `65521 ≤ sum2`), each split by `ite_both`, with both arms proved.
  - `return` by `enter_default`.
  - Every value slot is universally quantified.
- **bf-097 EXIT=1, stage 2 (the five loops, the join blocks, block 0, adler_safe):** 9 errors, and none of them in a `vrun`, a
  load bound or a branch decision.
  - **8 are in the IH applications' arithmetic.** omega meets `(la + 18446744073709551615#64).toNat` (and the `- 16`, `- 5552` and
    32-bit `n` forms) as an opaque atom, so `vomega` could not relate it to `la.toNat - 1`. **Fix:** Stepper gains `toNat_dec64`,
    `toNat_dec32` and `toNat_sub64` (generic). Each loop states its step's `toNat` in one `have` before its IH.
  - **1 is a slip:** an extra `)` in `eAdler_eq`, found by a paren count.
- **bf-098 EXIT=1:** the kernel rejected `toNat_dec64` and `toNat_dec32` ("deep recursion"); `toNat_sub64` passed. **bf-099 (probe):**
  four proofs of the decrement side by side all pass, on [propext, Quot.sound]. The rejected route was the
  `Nat.reducePow`/`Nat.reduceMod` simp; route C (`rw [toNat_add, toNat_ofNat]; omega`) replaces it.
- **bf-100 EXIT=1:** `norm_num` is not in the library's import closure, and the IH arithmetic still missed. The goal's
  `(la + c).toNat` carries the program's implicit width `Width.w64.n`; a lemma's carries `64`. They print alike, but omega sees
  two atoms. **Fix:** each IH fact is a `show` of the clean form (checked by the kernel as defeq), then `rw` by the `toNat` lemma,
  then `omega`.
- **bf-101 EXIT=0, GREEN (23 s): `adler_safe` on [propext, Classical.choice, Quot.sound].**
- **bf-102 EXIT=0: `adler_refuted`** on the same three axioms (2.2 s).
- **bf-103 EXIT=0, the red's control:** the same run from a 16-cell region reaches `done` (`adw16`). The two stores differ in cell
  15 and in R(0) (15 vs 16). The only operations in this run that read either are loads, and a load reads R(0) only through
  `i < R(0)`, which is equal for offsets below 15. So the stick is the first load at offset 15, which in block 24 is the 16th load.
  [CORRECTED 2026-12-01 by the 117th head, evidence READ-530 F2, in evidence's words: this line first said the stores differ
  "in cell 15 alone". AdlerRedControl.lean:4 carries the old sentence and is left unedited, because bf-103's header pins its
  sha; this line supersedes it.]

## The result
**`adler_safe (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2^64) (hL : len ≤ L) :
Triple (RegionAt b L f) (eAdler adler b len) (PostA b L f)`.** zlib's `adler32_z`, as clang -O0 compiles it and T translates
it (31 blocks, 35 loads, 175 layer ops, unmodified), is memory-safe at L2 for EVERY adler value and EVERY cell contents: no run
from a region of at least len cells faults, and a finishing run leaves the region unchanged. C2's assumption (buf ≠ null) is
carried by the precondition, which gives buf a capability. One cell short, there is NO triple (`adler_refuted`).

## The scores
| id | measured | verdict |
|---|---|---|
| AD1 | The chain fact closes by `rfl` at the default limits; the length is 30 (`example … = 30 := rfl`); `return` is the default (`ad_default : … = adRet := rfl`); the closedness lemma closes by `Atom.subst_wfB … rfl` (bf-093, bf-101). | **HOLDS** |
| AD2 | Stepper.lean grew 141 → 182 lines (+41 ≤ 60) and names no program (`grep -c` 0 for every program name; control `ldR` = 3). It gained `ld1`, `ite_both`, `vomega`, vstep's `mopR`/`ld1` alternatives, and `toNat_dec64`/`toNat_dec32`/`toNat_sub64`. Each new vstep alternative's red failed where its side condition is false, beside a green control (bf-095), after one fix to the closer (bf-094). The decrement lemmas needed one proof change (bf-098/099). | **HOLDS** (two fixes, named) |
| AD3 | `adler_safe` has two hypotheses, hlen and hL, and none on adler or f. Every one of the 9 `chk` ops is stepped by the same `mopR rfl rfl` alternative as the total ops, so no `chk` step needed a fact about a value. The three VALUE branches are split by `ite_both`, with both arms proved. | **HOLDS** |
| AD4 | Five loop lemmas:<br>• b10 (len < 16) and b26 (tail bytes): `o + la = len`, by induction on the trip count.<br>• b23 (tail-16) and b16 (outer NMAX): `o + la = len`, by STRONG induction on `la.toNat` (the prediction said "trip count"; a letter note).<br>• b18 (inner `do`): `o + 16·n + la = len` with `n ≥ 1`, by induction on n's trips, the outer triple as its exit.<br>Each states `0 ≤ o`, and `o ≤ len` follows from `la ≥ 0`. All are linear. adler and sum2 are universally quantified in every one. | **HOLDS** (letter note: two by strong induction on the length) |
| AD5 | GreenAdler.lean is 276 lines (≤ 400), with 0 `ite_true_rule`/`ite_false_rule` and 0 `set_option` (≤ 2 allowed). There are 34 block entries (`refine goA` ×33, `goR` ×1) and 29 `jA` jumps. | **HOLDS** |
| AD6 | `adler_refuted (Q) : ¬ Triple (RegionAt 0 15 (fun _ => 0)) (eAdler 1 0 16) Q`, for ANY postcondition, by BF6's route (bf-102). Its location is pinned by the control `adw16` (bf-103). | **HOLDS** |
| AD7 | 11 builds (bf-093 … bf-103 ≤ 20), at P2. Their own new outputs total 22.8 MB (`find .lake/build -newer logs/bf-092.log`), so each is under 30 MB. Data reads 17,965 MiB after them. | **HOLDS** |

## What it says
- **The stepper carried a real, unmodified C function at its price.** RESULTS-STEPPER re-priced this row at 200-350 lines plus
  30-60 of new rules. It took 276 lines (definitions included, evidence READ-532 F1's question) plus 41 of generic rules. The hand
  method's estimate was about 2,500. This is the program F1 said the stepper would pay on: 141 + 41 library lines, shared with
  sum_copy, against one 31-block function.
- **Safety was value-free, as PRICE-ADLER-TRIPLE claimed:** no fact about adler or sum2 entered, and the three value branches
  were proved in both arms.
- **Where the method cost builds:** omega's view of BitVec arithmetic (the `toNat` atoms, and an implicit width that prints like
  a literal) and a kernel-hostile simp route. None was in a block step: every vrun, load bound and branch stepped on its first
  green attempt.

## Addendum 2 (2026-12-01, the 117th head): evidence READ-530 (seat 7f29522562, @118,396,553), CONCUR, findings taken
- **F1 (MED), taken:** the moving-offset bound (every moving-slot offset stays in [0, len]) is discharged at every loop-head entry
  inside the proof: each `jA` into b10, b16, b18, b23 and b26 passes `0 ≤ o` and `o + … = len` by omega, kernel-checked.
  **`adler_safe` does not state it.** The result line above is about loads and is true of loads. This is a statement gap, not a
  proof gap, and adler32_z is not a counterexample. RESULTS-T-ADLER:33 is corrected in place. Home: evidence's (a), queued as
  STATUS-vir row 536 (T emits a `chk` when a moving slot is stored, so the same Triple discharges it for every later function).
- **F2 (LOW), taken:** bf-103's line is corrected in place in evidence's words (the stores also differ in R(0)).
- **F3 (LOW), taken:** GreenStep is green at the tip on the 182-line Stepper (bf-105: `loop_st` and `green_st` on the three axioms).
