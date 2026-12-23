# STATUS-vir row 546 stage V1: the fixed loop with user_args's contents — results against PREDICTIONS-SUDO-VALUE-1 (dc6d00d)

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`. The order of commits:
- price note and its interpreter check (4ac118d);
- predictions (dc6d00d);
- the first cut;
- bf-158 RED with 12 errors, and its fixes (5895d95);
- bf-159 GREEN, with two reds pinned to their lines (6afa077);
- then bf-160 and bf-161.

## The result
`Brownfield/GreenUnescV1.lean` is GREEN at its second build: bf-159, `saltbuild EXIT=0`, 0 errors in both orders, no sorry.
`u1V`, `u8V` and `put_snoc` are on `[propext, Classical.choice, Quot.sound]`.

**u1V, the loop at block 1, with the value invariant.** Take any (t, o, P) with:
- 0 ≤ o ≤ L, 0 ≤ t ≤ D and P.length = t;
- **P ++ unesc (bsR fr ff L o) = allU fr ff L**.

Then block 1's value triple holds from `put ua P fu`. Its premises are:
- L the least zero (0 ≤ L < Lf, a zero at L, NoZ L);
- hsz (D ≤ Lu);
- H9V: block 9 at t = D, with P a proper prefix of the whole output;
- H11V: block 11 at o = L, with P the whole output.

The proof is strong induction on L − o, as stage 1's u1. **The copy compresses, and the proof follows it:** each block-8 arrival
carries `P ++ byt o' :: unesc (bsR … (o' + 1)) = allU`, with o' = o for a kept byte and o' = o + 1 after block 7's `from++`.
Block 10's store then makes `put ua (P ++ [byt o']) fu` by `put_snoc`.

## Scores
| id | measured | verdict |
|---|---|---|
| UV1 | u1V closes on exactly the named hypotheses plus H9V and H11V, by strong induction on L − o, on the three axioms. | **HOLDS** |
| UV2 | **All six tests' Booleans are used.** Block 1 (zero: hb/hz), block 2 (backslash: h92/hne), block 3 (from[1] zero: hb1/hz1), block 4 (= 32), block 5 (≥ 9) and block 6 (≤ 13). Stage 1 used 2 of the 6. | **HOLDS** |
| UV3 | Three unesc lemmas: unesc_keep, unesc_sp, unesc_esc. One put lemma: put_snoc, with the cell index given as t by hP. The bsR unfolding under o < L: bsR_succ. **Two lemmas beyond those named:** bsR_end (the rest is empty at L) and put_nil (V2's entry; unused in V1). 0 stepper rules, 0 op facts, 0 library lines (`git diff --name-status dc6d00d 6afa077` adds files only, and edits attempts/UNESC-REDS.md). The existing module GreenStrlcpyV1 is imported, for `sext8_eq`. | **FALSE as written** (two lemmas more than named) |
| UV4 | **Six new bit-level lemmas, not ≤ 3:** `rd8`, one general read-back (a BitVec 8 test equals a Nat test, by 256 cases); its four instances, rd_bs, rd_sp, rd_ge9 and rd_le13, each by `decide +kernel`; and **`room_ge`**. room_ge says the room check TRUE gives t = D. It was not foreseen: stage 1 discarded the NULL branch's Boolean, and the value needs t = D there to make P the prefix of length D. sext8_ne and sext8_eq are reused. | **FALSE as written** |
| UV5 | **272 lines, in 200–330. 4 builds, in 3–7:** bf-158 red, bf-159 green, and bf-160 and bf-161 (the reds). Each was `ticket P2`. | **HOLDS** |
| UV6 | **R11** (unesc keeps every backslash, :28), bf-160: **ONE error, at :38**, `unsolved goals` in unesc_esc, as pinned at 6afa077. **That is not "at the skip trip", as UV6(a) worded it in advance:** the trips use unesc_esc as stated, so a spec mutant reds the spec lemma. **R12** (block 10's put lemma at t := P.length without hP, :162), bf-161: **ONE error, at :163**, `Application type mismatch` at `exact jU H`, as pinned. The store is at ua + t, and only hP makes that the put's next cell. | **(a) FALSE as worded; (b) HOLDS** |

## Slips (mine, disclosed)
- **bf-158, 12 errors:**
  - `rd8`'s implicit f and g cannot be inferred from a ∀-statement (4 errors), and `decide` over Fin 256 hit the recursion depth
    (4). Both were fixed by restating each read-back specialised and deciding it with `decide +kernel`.
  - A jump to block 9 was written as `goU` where stage 1 uses `jU` (1).
  - `[x] ++ l` needed `List.singleton_append` before a rewrite (1).
  - `sext8_eq` is in GreenStrlcpyV1, not imported (1).
  - `Nat.cast_zero` is not in this library (1).
- **A home path in a local commit:** bf-158.log carried one unredacted trace line, in local commit ea096b2, for about two
  minutes. My grep PRINTED the count (1) but did not GATE the commit. Amended to 5895d95, with the prefix rewritten as the earlier
  logs do (`~/fleet/`, `~/.elan/`). Never pushed. The range e546ce6..6afa077 now reads 0 added home-path lines.

## What this does NOT claim
- The value at the exits. That is V2: blocks 9 and 11–14, the entry, and the claim `unesc_fixed_value`.
- That T is correct, or anything outside the narrowed loop.

**What would show this file wrong:** a figure that does not re-drive from bf-158–bf-161 and the shas named, or a red that is not its
one-line `diff`.
