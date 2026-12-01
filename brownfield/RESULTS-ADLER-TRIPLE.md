# STATUS-vir row 530: adler32_z's memory-safety triple — scored as the builds land (PREDICTIONS-ADLER-TRIPLE AD1–AD7)

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. The predictions (a188e27) precede T's term in the tree
(d9b16fb) and every proof file. The writer is also the builder. **A non-author read is OWED.**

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
