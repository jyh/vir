# STATUS-vir row 534, stage 4: adler32_z's tail and the WHOLE value claim — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, at PRICE-ADLER-VALUE's stage 4 ("the tail loops and
the whole claim"), after stage 3 (1a59d45) and READ-534's corrections (493bfd5). **When this file is committed, no stage-4 proof or
mutant is in the tree.** The writer is also the builder.

## The path (IR: while.end103 … if.end188)
- Block 21, `if (len)`: on 0, to 29.
- 22, then 23, `while (len >= 16)`; 24 (`len -= 16; DO16(buf); buf += 16`), back to 23.
- 25, then 26, `while (len--)`; 27 (`adler += *buf++; sum2 += adler`), back to 26.
- 28: `MOD(adler); MOD(sum2)`. 29: `return adler | (sum2 << 16)`.

## The design
- Stage 3's `InvV` and `inv_step` carry the tail.
- After the NMAX loop, la < 5552, so every tail byte is fewer than 5552 bytes after the last reduction. inv_step's side condition
  holds throughout.
- The tail-16 trip gets its own lemma from the start (`y24body`), per stage 3's F1.
- `y21`'s `la = 0` arm goes straight to 29. There the "reduced" disjunct that stage 3 carries makes the values exact.
- The whole claim splits on len: len = 1 (stage 1's `adler_value1`), len < 16 (stage 2's `adler_value_short`), and len ≥ 16
  (block 0 → 6 → 8 → 15 → `x16` with `H21 := y21`).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| VD1 | **The whole claim:** `adler_value (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (hlen : len < 2 ^ 64) (hL : len ≤ L) (hb0 : len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521) : Triple (RegionAt b L f) (eAdler adler b len) (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len)))` closes on [propext, Classical.choice, Quot.sound]. It has no other hypothesis on adler or f. | an audit print; the axioms | another hypothesis, or a fourth axiom | blind |
| VD2 | The tail-16 loop closes with a per-trip lemma by the same `repeat (refine inv_step …)`, and the byte loop with one inv_step a trip. There is no `set_option`, and nothing new in StepperV or in stages 1–3's files. | the file; `grep -c set_option`; `git diff --stat 1a59d45` | a raised limit, or an edit to an earlier file | blind |
| VD3 | GreenAdlerV4.lean is ≤ 250 lines. The five stages' value files total ≤ 800 lines (the price's upper bound, counting AdlerSpec, StepperV and GreenAdlerV1–V4). | `wc -l` | > 250, or a total > 800 | blind |
| VD4 | **The red (M6, a one-line sed, a USE check only, not necessity):** with `hb0` deleted from `adler_value`, the ONLY error is at the len = 1 case, the obligation that hands `adler_value1` its bound. Necessity stays measured on the object (native control (ii)). | the mutant's bf log | a green mutant, or an error elsewhere | blind |
| VD5 | At most 12 builds for the stage, all P2, each on committed sources, each log gated on 0 home-path hits. | the logs; git log order | more than 12, or a build on uncommitted sources | blind |

**What it tests:** whether the stepper and two invariants (stage 2's exact sums, stage 3's congruence) carry an unmodified
31-block, 5-loop C function to its full functional specification, within the price's 550–800 lines.

**What would show this file wrong:** a row edited after a stage-4 proof file is committed.
