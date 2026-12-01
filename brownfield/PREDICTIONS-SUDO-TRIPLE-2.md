# STATUS-vir row 543 stage 2: m2 (the fix WITHOUT its room checks) is safe under the caller's sizing — predictions, BEFORE any proof

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`, after stage 1 (RESULTS-SUDO-TRIPLE-1, 600182a).
**When this file is committed:**
- the generated term is committed beside it: Brownfield/TL_unesc_m2_mc.lean, from T at a41be8e,
  `--layer --no-default --movechk --name tl_unesc_m2_mc`, 14,804 B, for object-SUDO/unescape_one_m2.O0.ll;
- no proof of it exists, and no build has run on it.

The term has 10 blocks: 0–8 are tested and 9 (while.end) is the default. Its layout is [size, size.addr, to, from.addr,
user_args, from], with no retval slot and no null flag, because m2 has one return.

## The claim (pinned here)
`unesc_m2_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int)) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr) (SU.PostU fr ua Lf Lu ff)`

- **One hypothesis, the caller's sizing.** from has a zero byte at some k with k + 1 ≤ Lu. The loop stops at from's LEAST zero
  L ≤ k, so this is exactly "L + 1 ≤ Lu", which sudo's sizing loop gives (size = strlen + 1 cells for one argument).
- **No hypothesis on size: m2 never reads it.** This is the price note's `hcall`, stated through a witness so that no "least"
  needs to be named.

## The predictions
| id | prediction |
|---|---|
| SM1 | **The claim closes on hzc alone**, on `[propext, Classical.choice, Quot.sound]`. |
| SM2 | **0 library lines and 0 op facts are added, and 0 new helper lemmas** (there is no room check). The file imports stage 1 for `PostU` and strlcpy's NoZ lemmas, and changes neither. |
| SM3 | **The structure.** The block-1 invariant is stage 1's plus **t ≤ o**: each trip writes one byte and consumes one or two. Block 8 (if.end, now the copy) is the join, with the next trip as its premise; it has six arrivals as in stage 1. **The tests whose Boolean the proof uses are exactly two:** block 1 (`*from`) and block 3 (`from[1] != 0`). Block 9's `*--to` needs the t = 0 split. |
| SM4 | **≤ 200 lines and ≤ 6 builds** (the price's stage 2 was 150–300 and 4–9), every build at P2 on committed sources. |
| SM5 | **Two one-line reds, each pinned to its line after the green and before its run.** R4: hzc's sizing weakened to k ≤ Lu, so it stops at block 9's trailing `' '`. That is W3's shape, the room checks' only job, seen in the proof. R5: the invariant's t ≤ o not carried, so it stops at block 8's store of the copied byte. |
| SM6 | **Custody:** T at a41be8e regenerates TL_unesc_m2_mc.lean byte for byte. |

**With stage 1, this is SI6's term half:** the room checks are not needed when the caller sizes user_args from the same string,
and stage 3's W3 refutation shows them needed when it does not.

**What would show this file wrong:** a second hypothesis; a library line changed; more than 200 lines or 6 builds; a red that stops
anywhere other than its pinned step.
