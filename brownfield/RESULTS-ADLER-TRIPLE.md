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
