# STATUS-vir row 548, D6 value stage DV2: the OUTER loop and the claim — predictions, pinned BEFORE any DV2 Lean

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`, after DV1 (RESULTS-SUDO-D6-VALUE-1, 42361ce; d3V green,
5/5 HOLD). The term is TL_unesc_packed_fixed_mc (unchanged). DV1 (GreenUnescD6V1) is not edited.

## The claim (pinned here; the proof's source must state it, up to binder names)
`unesc_packed_value (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
   (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
   (hseg : Seg fr Lf ff 0 zs) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
   (PostV fr ua Lf Lu ff (vOfP (joinS fr ff 0 zs) D) (hOfP ua fu (joinS fr ff 0 zs) D))`, with D = (BitVec.ofInt 64 size).toNat.

The definitions:
- `Seg o []` holds. `Seg o (z :: zs)` = o ≤ z ∧ z < Lf ∧ a zero at z ∧ `NoZr fr ff o z` ∧ `Seg (z + 1) zs`. These are the
  successive LEAST zeros: zs lists the argument ends, so k arguments, back to back.
- `joinS o []` = []. `joinS o (z :: zs)` = `unesc (bsR fr ff z o) ++ (32 :: joinS (z + 1) zs)`. This is S, each argument's
  unescape followed by one space.
- `vOfP S D` = if |S| ≤ D then user_args (V2's vT) else NULL (vF).
- `hOfP ua fu S D` = if |S| ≤ D then `put ua (S.dropLast ++ [0]) fu` (the last space overwritten by NUL) else
  `put ua (S.take D) fu`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| DX1 | The claim closes on exactly hsz, hk, hne and hseg, with no sizing equation, on the three axioms. hk ties k.addr's value to the argument count; hne is safety's k ≠ 0. | the source | another hypothesis | blind |
| DX2 | **The structure:** the outer loop d1V at block 1 by induction on j = k.addr's value, with invariant `P ++ joinS o zs' = S`, `zs'.length = j`, `Seg o zs'`, `P.length = t`, 0 ≤ t ≤ D, j = 0 → 1 ≤ t. Its succ case enters d3V with s := o and R := `32 :: joinS (z + 1) zs''`. d3V's two premises are discharged in place: H11d by ONE NULL lemma shared with block 13's NULL (P ++ q = S, q ≠ [], t = D ⇒ \|S\| > D and P = S.take D). H13 by block 13's lemma into the next outer trip. As in safety, block 1's test is decided by the stepper (no `ite_cases` there). | the source | another split, or an ite_cases at block 1 | blind |
| DX3 | **New lemmas beyond the definitions and the block lemmas: at most TWO.** `put_last` (overwriting the last of S with 0 gives `put (S.dropLast ++ [0])`) and the NULL lemma's list fact (P ++ q = S, q ≠ [], \|P\| = D ⇒ P = S.take D ∧ D < \|S\|). 0 library lines; DV1, V1 and V2 are reused by import (V2's vT/vF and the block-18 lemma shapes). | the source; `git diff` | a third helper, or a library line | blind |
| DX4 | **≤ 320 lines, ≤ 8 builds** (proof builds plus two reds), each `ticket P2` on committed sources. | the logs | more | blind |
| DX5 | Two one-line reds, pinned after the green: (a) `put_last`'s use replaced by the unoverwritten `put ua S fu` (the trailing space not overwritten), and (b) the claim's split moved to \|S\| < D. Each reds where its fact meets the proof, at lines pinned then. | the reds' logs | a red elsewhere than pinned | blind |

**What would show this file wrong:** a row edited after DV2's Lean is committed.
