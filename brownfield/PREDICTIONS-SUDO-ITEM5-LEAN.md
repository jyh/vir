# STATUS-vir row 704, step 2: the fix packet's item 5 for sudo CVE-2021-3156 (D6), as a THEOREM: PREDICTIONS

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`, after step 1 was scored (RESULTS-SUDO-ITEM5).
**Pinned before any build**, with the draft `Brownfield/GreenUnescD6P1V.lean` (373 lines) committed beside this file, unbuilt.

## The object
- p1's term is T's `--movechk` term of `object-SUDO/unescape_packed.O0.ll`, already generated as `Brownfield/TL_unesc_packed_mc.lean`.
  It is not regenerated and not edited.
- p2's value is DV2's `Brownfield.SD.unesc_packed_value` (bf-174). It is imported and not edited.
- The domain is step 1's, transcribed: `hitsBug` is the census tool's `hitsBug`, with the same three cases. `NoBug` applies it to every
  argument that `Seg` delimits. The clause |S| ≤ D is a hypothesis.

## The claims (the draft's names)
| id | prediction |
|---|---|
| IL1 | **`unesc_packed_p1_value`**: p1's VALUE on the domain. Its hypotheses are DV2's four (hsz, hk, hne, hseg), plus `hnb : NoBug fr ff 0 zs` and `hSD : \|S\| ≤ D`. The result is user_args itself, from is unchanged, and user_args holds S with its last byte overwritten by NUL, then fu. **The axioms are exactly propext, Classical.choice and Quot.sound.** |
| IL2 | The inner loop `d3V` carries DV1's invariant plus `hitsBug (bsR fr ff z o) = false`. **The bug clause is used at exactly ONE place: where a backslash is read, it rules out o + 1 = z.** No data test of p1's decides that case. t < D comes from the invariant, through `unesc_len_pos`, because p1 has no room check. |
| IL3 | The outer loop `d1V` is DV2's induction on k.addr's value, with NoBug carried and the NULL arms gone. Block 12 is the chain's default (block_map's known split), reached by `goRP`. |
| IL4 | **`unesc_item5`, ITEM 5:** on the domain, p1's term and p2's term satisfy the SAME value triple from the same precondition. It needs no lemma beyond IL1, `unesc_packed_value` and `if_pos`. |
| IL5 | **`p1_value_needs_domain`:** IL1's statement without `hnb` is FALSE. DI4's V2 meets every other hypothesis (\|S\| = 4 ≤ 4: each `by decide`, plus RefuteUnescD6's `segV2`), and `p1_refuted_V2` refutes it. |
| IL6 | **The reds, each by a once-only replacement into attempts/ (tools/mk_item5_reds.py), built after the green.** **R1, the domain:** hitsBug's `[b] => b == 92` (line 76) becomes `[b] => false`. Predicted: EXACTLY ONE error, at line 204 (`exact absurd hnb (by decide)`, the bug clause's one use). **R2, the spec:** line 331's post becomes `put ua (joinS fr ff 0 zs) fu` (no NUL). Predicted: EXACTLY TWO errors, at line 334 (`exact jP (d0V …)`) and line 347 (unesc_item5's `refine`, which applies the mutated statement). Errors are counted in both orders, with `saltbuild EXIT=1`. |
| IL7 | **The first build is GREEN.** If it is not, every error lies in a NAMED risk site: d12V (a store and a `ret` in ONE block, where D6 had two), the three hitsBug simp lemmas, `unesc_len_pos`, or IL5's `decide` over joinS. |
| IL8 | At most 6 builds (≤ 4 to green, plus the 2 reds). Each is `ticket P2` through `logged-build.sh` on committed sources, numbered from bf-350. **0 library lines:** `git diff` over GreenUnesc*, Stepper*, TL_*, RefuteUnesc* and SudoWit* is empty from this pin to the RESULTS commit. |

## Limits, stated before the run
- This is partial correctness, as every theorem here is. A Triple says no run faults and every finishing run meets the post. It
  does not say a run finishes.
- T is trusted. The theorem is about `TL_unesc_packed_mc` as printed. Step 1's two axes are the check that does not pass through T,
  on 60,605 cases.
- Item 5 here covers the D6 form at L2. Carrying it to the x86 we proved is row 705.

## What would show this file wrong
A verdict that is not read from a `saltbuild EXIT=` line and its errors, or a red that is not its one-line `diff`.
