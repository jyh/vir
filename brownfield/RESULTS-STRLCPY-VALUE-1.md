# STATUS-vir row 540, stage V1: strlcpy's copy loop with dst's contents — RESULTS

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, against PREDICTIONS-STRLCPY-VALUE-1 (SV1–SV5, pinned at
ca35c96 before any value proof). The author built row 537 and wrote these predictions after seeing its proof.

## The result
- **`Brownfield.SL.strlcpy_v1` is GREEN** (bf-141, the FIRST build, `saltbuild EXIT=0`, 0 errors in both orders) on [propext,
  Classical.choice, Quot.sound]. From strlcpy's entry with dst = fd, under `PostV` (the result R, src unchanged, dst = h; R and h are
  parameters here), given 0 ≤ dsize ≤ Ld, the least zero L (0 ≤ L < Ls, `ofInt 8 (fs (s + L)) = 0`, `NoZ s fs L`) and block 8's
  value triple as a premise (`H8V`, stage V2's to prove).
- **The copy loop `s2V`** carries row 537's invariant plus `g = cpyAt d s fs fd o`. The one diagnostic is a linter warning, At8V's
  unused `Ls`. It hands block 8 `At8V`:
  - **the count's end:** row 537's facts, plus g = cpyAt o;
  - **the copied zero:** o = L + 1, L + 1 < dsize and g = cpyAt (L + 1). There o = L comes from NoZ o, NoZ L and the two zero
    bytes.

## Scores
| id | measured | verdict |
|---|---|---|
| SV1 | `s2V`'s hypotheses are row 537's `s2` plus exactly `g = cpyAt d s fs fd o`, by the same induction, one trip per step, 0 `set_option`. **0 lines changed** in Stepper, StepperV, Green, TL_strlcpy_mc, GreenStrlcpy1 and GreenStrlcpy2 (`git diff --quiet 1d949b9 HEAD`, rc 0; the control GreenStrlcpyV1 reads rc 1). | **HOLDS** |
| SV2 | Each trip's store closes by `cpyAt_succ` (`update (cpyAt … o) (d + o) w = cpyAt … (o + 1)`, `funext` plus an omega case split), used once in each arm of the byte test. No RegionAt congruence lemma: the invariant is an equation of functions. The base case `cpyAt_zero` (`cpyAt … 0 = fd`) is an equation, not an update lemma. | **HOLDS** |
| SV3 | ONE new byte fact, `sext8_eq` (`signExtend 32 x = 0#32 → x = 0`), proved from `toInt_signExtend_of_le` and `toInt_inj`. 0 `bv_decide`, and the axioms are the three (no `Lean.ofReduceBool`). The case split o < L or L < o refutes one zero byte against NoZ, giving o = L. | **HOLDS** |
| SV4 | `attempts/StrlcpyVMut1.lean`, one line (`a < d + o` → `a ≤ d + o` in `cpyAt`): **bf-142 RED, THREE errors.** They are `cpyAt_zero` :26 (omega cannot refute a = d) and `cpyAt_succ` :40 and :41 (each by_cases arm rewrites with the unmutated condition, so each `rw` finds no pattern). 0 errors elsewhere: `s2V`, `s0V` and `strlcpy_v1` carry sorryAx only through the two lemmas. The count of three was my expectation, committed after seeing the proof and before the run (64f66d9). | **FALSE as written** (3 errors, not 2); both named declarations and only those |
| SV5 | **143 lines ≤ 210; 2 builds ≤ 6** (bf-141 green, bf-142 the red), each `ticket P2`, each on committed sources (f861015 for bf-141, 64f66d9 for bf-142). Home-path lines: 0 in both logs. | **HOLDS** |

## What this does NOT claim
- **The value claim.** `strlcpy_v1` assumes `H8V`: the NUL store, the scan's stop at L, the return and the final dst are V2's.
- That T is correct: the proof is about TL_strlcpy_mc as printed.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named, or a mutant that is not the
one-line change `diff` shows.
