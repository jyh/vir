# STATUS-vir row 540, stage V1: strlcpy's copy loop WITH dst's contents — predictions, pinned BEFORE any value proof

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, at PRICE-STRLCPY-VALUE's default (6007253). **When this
file is committed, no strlcpy value proof is in the tree.** The author built row 537 and has seen its proof.

## Stage V1's scope
A new file GreenStrlcpyV1.lean (importing GreenStrlcpy2; the safety files are not edited) contains:
- the value post `PostV` (the result R, src unchanged, dst = h);
- `cpyAt d s fs fd o` (the first o cells copied in the term's stored byte reading, fd beyond);
- the loop's value triple `TV`, and the copy loop from block 0 to block 8.

Block 8's value triple is a PREMISE, with `At8V` handing over g and the exit kind: the count's end (nleft = 0, o = dsize − 1 or
dsize = 0, NoZ o, g = cpyAt o) or the copied zero (nleft ≠ 0, o = L + 1, g = cpyAt (L + 1)). L is the least zero:
0 ≤ L < Ls, `ofInt 8 (fs (s + L)) = 0`, `NoZ s fs L`.

## Predictions
| id | prediction | falsified if | written |
|---|---|---|---|
| SV1 | The copy loop closes with row 537's invariant plus exactly ONE conjunct, `g = cpyAt d s fs fd o`, by the same induction on nleft, one trip per declaration. **0 lines change** in Stepper, StepperV, Green, TL_strlcpy_mc, GreenStrlcpy1 and GreenStrlcpy2. | another conjunct; a rule added; a limit raised; any of those files changes | after row 537 |
| SV2 | Each trip's store closes by ONE update lemma: `Function.update (cpyAt … o) (d + o) w = cpyAt … (o + 1)`, for 0 ≤ o and w the stored byte, by `funext` and an omega case split on the address. No RegionAt congruence lemma is needed: the invariant is an equation of functions. | a congruence lemma, or a second update lemma | after row 537 |
| SV3 | The copied-zero exit needs ONE new byte fact, the converse of `sext8_ne` (`signExtend 32 x = 0 → x = 0` on BitVec 8), proved without `bv_decide`. Then o = L comes from NoZ o, NoZ L and the two zero bytes, by omega cases. | a second byte fact, or `bv_decide` (`Lean.ofReduceBool` in the axioms) | after row 537 |
| SV4 | **The red:** a one-line mutant of `cpyAt`'s test, `a < d + o` → `a ≤ d + o`, gives **exactly TWO errors**: the update lemma (its statement is false at a = d + o + 1, where the mutant reads the byte, and the update leaves fd), and `cpyAt_zero`, the entry's `cpyAt … 0 = fd` (the mutant reads the byte at a = d). The loop lemma and the entry are not among them: they use both lemmas by name. | another count, or another declaration | after row 537 |
| SV5 | **≤ 210 lines** in GreenStrlcpyV1.lean and **≤ 6 builds** (the red included), P2, each on committed sources, each log gated on 0 home-path lines. | more of either | after row 537 |
