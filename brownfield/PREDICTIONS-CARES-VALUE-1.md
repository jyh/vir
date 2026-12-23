# STATUS-vir row 709 step 4, value stage CV1: p2's writer's two INNER loops with their values — predictions, pinned BEFORE any CV1 Lean

Written 2026-12-04 by the 165th vir head on local branch `brownfield-layer`, after step 2's safety (RESULTS-CARES-SAFE, b018b25)
and step 3's refutation (RESULTS-CARES-REFUTE, eef3b21). The term is TL_cares_encode_fixed_mc (unchanged). Template: sudo D6's
value, split in two stages (PREDICTIONS-SUDO-D6-VALUE-1/2: 166 + 202 lines). c-ares's is split the same way:
- **CV1** (this file): the COUNT loop at block 8 with len's value, and the COPY loop at block 19 with q0's contents, each with
  one premise at its exit;
- **CV2:** the outer loop at block 4, D4's start (blocks 0–3), the two -1 exits, the length byte (block 18), the final zero, the
  whole-name spec and the claim.

## The design (pinned here)
- **One label's scan, `lab : List Nat → List Nat × List Nat`,** over name's bytes before its first zero (so every byte is
  nonzero): `lab [] = ([], [])`; a '.' (46) stops it, `lab (46 :: r) = ([], 46 :: r)`; a backslash (92) with a next byte keeps
  that byte and skips both, `lab (92 :: c :: r) = (c :: (lab r).1, (lab r).2)`; any other byte, and a backslash with no next
  byte, is kept: `lab (b :: r) = (b :: (lab r).1, (lab r).2)`. This is C's `*p && *p != '.'` loop with its escape test, read
  over a list. `.1` is the label (escapes applied) and `.2` the rest (from the '.', or []).
- **The value triple `TCV`** is TC (safety's triple, same state `sC`) into sudo's `PostV name q0 Ln Lq fn v0 hU` (the result is
  v0, name unchanged, q0 holds hU), with v0 and hU fixed for the whole run (CV2 supplies them).
- **The first zero:** both lemmas take SL's `NoZ name fn z` (no zero in [0, z)) beside safety's hz0 at z. **It is the ONE
  hypothesis that CV1 adds to d8's and d19's.** Safety needed any zero; the value needs the first.
- **`c8V` (the count loop)**, by strong induction on (z − p).toNat, with len = `BitVec.ofNat 64 c` for a count c: from (c, p),
  given the exit premise at block 16 with len = `ofNat 64 (c + |(lab s).1|)` and p = `z − |(lab s).2|`, where s = `bsR name fn z
  p` (name's bytes in [p, z)), block 8 holds.
- **`c19V` (the copy loop)**, by strong induction on (z − p).toNat: from (t, p) with q0 holding `put q0 W fq` and |W| = t, given
  the exit premise at block 27 with t + |(lab s).1|, p = z − |(lab s).2| and q0 holding `put q0 (W ++ (lab s).1) fq`, block 19
  holds. Safety's bounds stay (m ≤ p ≤ z, 0 ≤ t ≤ p + 1, z + 2 ≤ Lq).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| CW1 | `c8V` and `c19V` close over p2's term on the design above, each by strong induction on (z − p).toNat. Axioms are `[propext, Classical.choice, Quot.sound]`. | the bf log | another premise, or an axiom beyond the three | blind |
| CW2 | **0 library lines** (GreenCaresSafe, GreenUnescV1, GreenUnesc1, GreenStrlcpy1/2, GreenStrlcpyV1, Stepper, StepperV: `git diff` empty). Reused by import: sC, FatC, FatC_subst, goC, jC, ite_cases, sext8_ne, sext8_eq, not_dec_true, dec_false, NoZ, rd8/rd_bs, byt, bsR/bsR_succ/bsR_end, put/put_snoc, PostV. **New:** `lab`, `TCV`, the '.' read-back `rd_dot` (rd_bs's shape at 46), and **at most THREE helper lemmas**. | the source | a library line, or a fourth helper | blind |
| CW3 | **The case tree is d8's and d19's, block for block** (8–15 and 19–26). In the value proof **every test's Boolean is used**: blocks 8, 10, 11, 12 and 19, 21, 22, 23, so `ite_cases` appears 8 times (4 per lemma, as in safety). Safety ignored four of them (10, 11, 21, 22: the '.' and the backslash); the value cannot. | the source | a different count, or a Boolean unused | blind |
| CW4 | **≤ 260 lines, ≤ 6 builds** (proof builds, then two reds), each at P2 through ../saltbuild.sh on committed sources. | the logs; `wc -l` | more | blind |
| CW5 | **Two one-line reds, pinned to their lines after the green and before their runs:** (a) NoZ unused where the count loop meets a zero (block 8's exit: a zero at p must be z for `lab` to end there); (b) the copy loop's contents not advanced at block 25's store (W not extended by the stored byte). | the reds' logs | a red elsewhere than pinned | blind |

**What would show this file wrong:** a row edited after CV1's Lean is committed; a hypothesis added beyond NoZ.

**Not in this pin:** CV2 (the outer loop, D4, the -1 exits, the length byte, the final zero, the whole-name spec, the claim).
