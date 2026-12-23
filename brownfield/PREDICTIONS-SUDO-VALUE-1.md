# STATUS-vir row 546 stage V1: the fixed unescape loop WITH user_args's contents — predictions, BEFORE any proof

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`, after PRICE-SUDO-VALUE (4ac118d).
**When this file is committed:**
- no V1 Lean exists, and no build has run on it;
- the term is stage 1's, unchanged: TL_unesc_fixed_mc.lean (T at a41be8e).

## The claim (pinned here)
One new file, `Brownfield/GreenUnescV1.lean` in namespace `Brownfield.SU`. GreenUnesc1 is not edited, and its chain, goU, jU,
room_lt and u7's shape are reused.

**The spec:**
- `byt fr ff j = (ofInt 8 (ff (fr + j))).toNat`. That is the byte as block 10 stores it (`toIntU 8 ∘ ofInt 8`).
- `isSp`, D4's C-locale isspace (32, or 9–13).
- `unesc : List Nat → List Nat`, structural and two-step, as in PRICE-SUDO-VALUE.
- `bsN fr ff k o`, the k bytes from index o.
- `put ua P fu`, user_args holding P from its base and fu beyond.

**The post** has its parameters fixed for V2, as strlcpy's V1 did. `PostV fr ua Lf Lu ff v0 h` is: the result is v0, from is
unchanged, and user_args holds h.

**`u1V`, the loop at block 1.** Take any (t, o, g) with:
- 0 ≤ o ≤ L and NoZ fr ff o (L the least zero, as strlcpy's value: 0 ≤ L < Lf, a zero at L, NoZ L);
- 0 ≤ t ≤ D (D = sa.toNat ≤ Lu);
- **∃ P, g = put ua P fu ∧ P.length = t ∧ P ++ unesc (bsN fr ff (L − o).toNat o) = unesc (bsN fr ff L.toNat 0)**.

Then block 1's value triple holds, given two premises that V2 discharges:
- **H9V**: block 9 (NULL in the loop) from t = D with P a proper prefix of unesc bs;
- **H11V**: block 11 (while.end) from o = L with P = unesc bs.

## The predictions
| id | prediction |
|---|---|
| UV1 | **u1V closes** on exactly the hypotheses above plus H9V and H11V, by strong induction on L − o as stage 1's u1. It is on `[propext, Classical.choice, Quot.sound]` at most. |
| UV2 | **The tests whose Boolean is USED are all six of blocks 1–6.** Stage 1 used blocks 1 and 3 and discarded the Booleans of 2, 4, 5 and 6 (`ite_cases` both arms). The value needs 2 (backslash or not) and 4–6 (isspace) to choose `unesc`'s arm. |
| UV3 | **The compression closes by three `unesc` lemmas:** keep (b ≠ 92), single ([b]) and escape-or-keep on `92 :: c :: r` by isSp c. Add **one put lemma** (`put ua (P ++ [x]) fu = Function.update (put ua P fu) (ua + P.length) x`) and one bsN unfolding under o < L. No stepper rule, op fact or library line is added. |
| UV4 | **At most three new bit lemmas** read the tests back to `byt`: the backslash compare (sext 8→32 = 92), the space compare (= 32), and the range pair (≥ 9, ≤ 13). Existing lemmas (sext8_ne, sext8_eq, toIntU8') are reused where they fit. |
| UV5 | **Size: 200–330 lines and 3–7 builds**, each `ticket P2`. |
| UV6 | **Reds, pinned to their lines AFTER the green and BEFORE their runs:** (a) the spec mutant that keeps every backslash fails at the skip trip (block 7's arm into block 8); (b) dropping P's length fact fails at block 10's store (the put lemma's index). |

**What would show this file wrong:** a hypothesis beyond those named; a test whose Boolean is not needed; a stepper or library change;
more than 330 lines or 7 builds.
