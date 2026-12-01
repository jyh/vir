# STATUS-vir row 546 stage V2: the fixed loop's VALUE — results against PREDICTIONS-SUDO-VALUE-2 (0190f0b)

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`. The order of commits:
- predictions (0190f0b);
- the first cut;
- bf-162 RED, 4 errors, and its fixes;
- bf-163 GREEN, with two reds pinned to their lines (43852a3);
- then bf-164 and bf-165.

## The result
`Brownfield.SU.unesc_fixed_value` is GREEN at the second build: bf-163, `saltbuild EXIT=0`, 0 errors in both orders, no sorry,
on `[propext, Classical.choice, Quot.sound]`.

`unesc_fixed_value (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int)`, with hypotheses:
- hsz: `(ofInt 64 size).toNat ≤ Lu`;
- 0 ≤ L, L < Lf, `ofInt 8 (ff (fr + L)) = 0`, and `NoZ fr ff L`.

It concludes `Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostV fr ua Lf Lu ff (vOf A D) (hOf ua fu A D))`,
where A = allU fr ff L (the unescape of from's bytes before L) and D = (ofInt 64 size).toNat. Spelled out:
- **|A| < D:** the result is user_args itself (`pair true 0`), and user_args = A, then a NUL, then fu;
- **D ≤ |A|:** the result is NULL (`pair false 0`), and user_args = A's first D bytes, then fu;
- **from is unchanged** in both cases.

**Row 546's claim, with stage 1's safety, is now the VALUE of the CVE-2021-3156 fix (narrowed) over T's unmodified term.** The fixed
loop writes exactly sudo's unescape and NUL-terminates it when it fits, and returns NULL with a counted prefix when it does not. It
needs no sizing equation. The price note checked this claim against T's interpreter on 24,920 runs before any proof; this is the
proof.

## Scores
| id | measured | verdict |
|---|---|---|
| UW1 | The claim closes on exactly hsz and L's four facts. The route is V1's u1V at (0, 0, []) after block 0 (`put_nil` for fu), with H9V and H11V discharged per case. It is on the three axioms. | **HOLDS** |
| UW2 | The split is |A| < D. When |A| < D, H9V is VACUOUS by lengths (P ++ q = A, q ≠ [], |P| = D gives |A| > D). **When D ≤ |A|, NO premise is vacuous:** block 11 IS reached, at t = |A| = D, and goes NULL (u11F). **room_ge and room_lt close nothing in V2.** The stepper decides block 11's room check from the context (t < D, or t = D) by vstepV's `ite_true_rule`/`ite_false_rule`, before `ite_cases` could be applied. That is why bf-162's two `ite_cases` lines failed. | **FALSE as written** |
| UW3 | NULL in the loop: A.take D = P by `List.take_left` (from P ++ q = A and |P| = D). NULL after the loop: t = |A| = D, so A.take D = A by `List.take_of_length_le`. | **HOLDS** |
| UW4 | Block 13's two arms (t = 0, and t ≠ 0 with its probe) close the same way. `put_snoc` gives the NUL's cell, and the ' ' overwritten at that cell closes pointwise inline (`funext`, `Function.update_apply`, `split_ifs`, `omega`). No separate update lemma was needed. | **HOLDS** (inline, 0 lemmas, where "one" was predicted) |
| UW5 | **136 lines, in 100–200. 4 builds, in 2–6:** bf-162 red, bf-163 green, and bf-164 and bf-165 (reds). Each was `ticket P2`. The V1 file is unchanged (`git diff a1252d3 HEAD` over it: 0 lines). 0 library or stepper changes: since 0190f0b, only files were added, plus attempts/UNESC-REDS.md. | **HOLDS** |
| UW6 | **R14** (the split moved to U ≤ D in vOf, hOf and the proof's by_cases, 3 lines), bf-165: **ONE error, at :115** as pinned. omega cannot show t < D for block 11's success arm at t = |A| = D. So the boundary U = D is where the claim's case split is forced. **R13** (the success value without its trailing NUL, :22), bf-164: it reds at **:106** as pinned, but with **TWO errors**, at :106 and at :95 (the theorem's own line). **Both are heartbeat timeouts in `whnf`, not the type mismatch pinned:** the unifier unfolded `put ua (A ++ [0]) fu` against `put ua A fu` until the budget ran out. The mutated claim is false (fu at ua + |A| is arbitrary, and the term writes 0 there), but this red does not DISPLAY the mismatch. | **(a) FALSE as pinned** (count and mechanism); **(b) HOLDS** |

## Row 546 whole (V1 + V2)
- **Two files, 408 lines (272 + 136), and 8 builds (4 + 4), against the price's 380–600 lines and 8–14 builds.**
- No stepper rule was added; there is no hypothesis beyond hsz and the least zero L. The price note's "what would show it wrong"
  list is clear.
- 12 predictions over the two stages: **7 HOLD, 5 FALSE as written** (UV3, UV4, UV6(a), UW2, UW6(a)).
  - Four of the five misjudged WHERE or HOW something closes or fails: an extra spec lemma, an unforeseen room lemma, a red landing
    in the spec lemma, the stepper deciding a branch.
  - The fifth, UW6(a), is a red whose mechanism was a timeout.
  - None found a claim false.
- Slips: V1's are disclosed in RESULTS-SUDO-VALUE-1. In V2, bf-162's log carried one home path, which was redacted before its
  commit (gated, this time).

## What this does NOT claim
- That T is correct. The proof is about TL_unesc_fixed_mc as printed.
- Overlapping from and user_args: the `∗` is separating.
- Anything about the unnarrowed loop (D5: one argument, with the caller's buffer), or about the bytes outside 0–255. The
  interpreter check's alphabet had none; the proof covers every cell value, read by `ofInt 8`.

**What would show this file wrong:** a figure that does not re-drive from bf-162–bf-165 and the shas named, a red that is not its
stated line diff, or a statement that differs from the source at 43852a3.
