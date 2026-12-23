# STATUS-vir row 548, D6 value stage DV1: the INNER loop with user_args's contents — predictions, pinned BEFORE any DV1 Lean

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`, after D6's safety (RESULTS-SUDO-D6-SAFE, 69abe3e).
The term is TL_unesc_packed_fixed_mc (unchanged). The narrowed value was split in two stages: V1 (the loop, u1V) and V2 (the claim).
D6's is split the same way:
- **DV1** (this file): the inner loop at block 3, with premises at its two exits;
- **DV2:** the outer loop, the separator, the tail and the claim.

## The design (pinned here)
- **S**, the whole output, is the arguments' unescapes, each followed by one space (32). The argument boundaries are the
  successive LEAST zeros. The claim (DV2) is:
  - when |S| ≤ D: user_args = S with its last byte replaced by NUL, and the result is user_args;
  - otherwise: NULL, with S's first D bytes written.
- **DV1's lemma `d3V`** is stated for one argument, from s to its least zero z, with R the output after this argument. Its
  invariant at block 3 is `P ++ unesc (bsR fr ff z o) ++ R = S`, `P.length = t`, user_args = `put ua P fu`, s ≤ o ≤ z, and no
  zero in [s, z), which is a new RELATIVE form `NoZr`, since V1's NoZ counts from 0.
- **Two premises:**
  - H11 (NULL in the loop at t = D, with `P ++ q = S`, q ≠ []);
  - H13 (the exit at o = z, with `P ++ R = S`).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| DW1 | `d3V` closes over D6's term on the design above, by strong induction on (z − o).toNat. Axioms are `[propext, Classical.choice, Quot.sound]`. | the bf log | another premise, or an axiom beyond the three | blind |
| DW2 | **0 library lines** (GreenUnesc1, GreenUnescV1, GreenUnescD6, Stepper, StepperV: `git diff` empty). V1's spec and lemmas are reused by import: unesc and its three equations, bsR_succ/bsR_end, byt, put/put_snoc, rd_bs/rd_sp/rd_ge9/rd_le13, isSp_t/f1/f2, room_ge, dec_false, PostV. **New:** the D6 value triple `TVd`, `NoZr`, and at most ONE helper lemma. | the source | a library line, or a second helper | blind |
| DW3 | **The case tree is u1V's, block for block** (D6's 3, 4, 5, 6, 7, 8 for V1's 1–6; 9 for 7; 10 for 8; 12 for 10). In the value proof **every test's Boolean is used**: blocks 3, 4, 5, 6, 7, 8 and 10. So `ite_cases` appears 7 times. Unlike safety, the outer `k.addr` test is not in DV1. | the source | a different count | blind |
| DW4 | **≤ 220 lines, ≤ 6 builds** (proof builds, then two reds), each `ticket P2` on committed sources in the existing built tree. V1 was 272 lines with the spec; DV1 reuses the spec. | the logs; `wc -l` | more | blind |
| DW5 | **Two one-line reds, pinned to their lines after the green and before their runs:** (a) R dropped from the copy's next-trip invariant, and (b) the NoZr fact unused at the `from[1] = 0` case. | the reds' logs | a red elsewhere than pinned | blind |

**What would show this file wrong:** a row edited after DV1's Lean is committed.
