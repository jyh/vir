# STATUS-vir row 548, D6 reds: results against PREDICTIONS-SUDO-D6-REDS (3e1fde8)

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. The order of commits:
- predictions, with p1's generated term and the generated witnesses (3e1fde8);
- the first cut (5681e2c);
- bf-177 GREEN at its first build (ceee37b);
- the two reds pinned to their lines (acaccff);
- bf-178 and bf-179.

## The result
`Brownfield.SRD` is **GREEN at the first build** (bf-177, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; 7 declarations
printed, each on `[propext, Classical.choice, Quot.sound]`). **sudo 1.9.5p1's loop over packed arguments (p1, D6) has NO triple
at either witness's precondition, whatever the postcondition.**
- On V2 (`\` NUL `x` NUL `AAAA` NUL, k = 2, size = Lu = 4), its S1 run sticks at to's probe of user_args[4]: the heap WRITE past
  user_args, over two arguments, under the caller's sizing.
- On V1 (`\` NUL `x` NUL), it sticks at the read of from[4].

Against the greens: **D6 safety's statement and DV2's value statement, as proved for p2's term, are both FALSE for p1's term.** V2
meets every hypothesis of each.

## Scores
| id | measured | verdict |
|---|---|---|
| DR1 | `p1V2`: the kernel's `runIR 500` from `wst bV2 LuV2` gives `stuckAt 9 4`, by `decide`. `p1_refuted_V2` gives ¬ Triple for every Q, through `refute_of_stuck` with `t := fun a b c => tl_unesc_packed_mc a b c kV2`. | **HOLDS** |
| DR2 | `p1V1`: `stuckAt 0 4` (the read past from). `p1_refuted_V1` follows the same way. The kernel agrees with T's interpreter on both cells. | **HOLDS** |
| DR3 | `controls`: p2's D6 term is `done` on V1, V2 and V3, and p1 is `done` on V3, all within 500, by one `decide`. | **HOLDS** |
| DR4 | `D6Safe tl_unesc_packed_fixed_mc` and `D6Value tl_unesc_packed_fixed_mc` hold as `example`s, by unesc_packed_safe and unesc_packed_value. `d6safe_false_p1` and `d6value_false_p1` are green, by V2: hsz, k ≠ 0, Args at zeros 1 and 3 (inline), hk = \|zsV2\|, hne, and `segV2`. | **HOLDS** |
| DR5 | **0 library lines:** `git diff 3e1fde8 HEAD` over Refute, RefuteUnesc, TLRefute, SudoWit and GreenUnescD6/V1/V2 is empty. `refute_of_stuck`, `pre_of`/`wst`, `stuckAt`, `doneB` and `byteF` come by import. **No new route lemma.** **One helper beyond the definitions: `segV2`.** `frag_pp`/`lift_pp` (per term) and `preV1`/`preV2` (per witness) are RefuteUnesc's instance forms (its `frag_p1`, `preW1`), counted with the definitions. **123 lines ≤ 160. 3 builds ≤ 5** (1 proof, 2 reds), each `ticket P2` on committed sources. | **HOLDS** (the instance lemmas' reading disclosed) |
| DR6 | **C** (= DR6 (a); p1V2's index moved to 3, :38): bf-178 gives **ONE error at :39**, p1V2's `decide` ("proved that the proposition … is false"), as pinned. **D** (= DR6 (b); p2 on V2 claimed `stuckB`, :52): bf-179 gives **ONE error at :55**, controls' `decide`, as pinned. Each run reads `saltbuild EXIT=1`. | **HOLDS** |

**The D6 reds whole: 6 of 6 predictions HOLD**, with one file of 123 lines and 3 builds. The proof was green at the first build.

## Row 548 as a whole (D6, the in-lane narrowing of SURVEY-SUDO-D6 arm (A))
- **p2 (the fix):**
  - SAFE (unesc_packed_safe, bf-167);
  - its VALUE proved (unesc_packed_value, bf-174): user_args holds the arguments' unescapes joined by single spaces then NUL, or the
    result is NULL with a D-byte prefix;
  - no sizing equation in either.
- **p1 (1.9.5p1):**
  - refuted at a two-argument witness that meets both statements' hypotheses;
  - its first fault there is the heap write past user_args (CVE-2021-3156's shape), here over packed arguments.

## What this does NOT claim
- That T is correct: every claim is about T's terms as printed (a41be8e).
- The upstream outer loop (av[] with separate allocations), which needs G1 (SURVEY-SUDO; his fork).

**What would show this file wrong:** a figure that does not re-drive from bf-177..179 and the shas named; a kernel run that
disagrees with logs/t548-witness.out; a red that is not its one-line `diff`.
