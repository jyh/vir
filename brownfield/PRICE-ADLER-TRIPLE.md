# STATUS-vir row 530: adler32_z's memory-safety triple at L2 — the price, before any proof

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`, from measurement only (no build). Row 531 (b364ded)
made T accept adler32_z. This note asks what the L2 triple costs by the method that proved sum_copy's (Green.lean, BF5), and it
names a default. The writer is also the builder.

## The measurement (T at b364ded, `--layer --no-default --lean`, the output kept out of the tree)
| term | bytes | loads | layer ops (`letOp (.m …)`) | blocks | loops |
|---|---|---|---|---|---|
| sum_copy (T_sum_copy.lean, non-layer) | 4,820 | 2 | 0 | (spike) | 1 |
| adler32_z | 44,467 | 35 | 175 | 31 | 5 (`len < 16`'s, NMAX's outer and inner, the tail's two) |

sum_copy's green triple took 269 lines by hand: OBJECT-L2 §5's rules one step at a time, and an induction per loop on the trip
count. **At the same rate adler32_z is about 9×: some 2,500 lines, with 175 layer steps that sum_copy never had.** That is the
finding. The hand method does not scale to a real 31-block function.

## What safety needs, and what it does not
- Safety is: no fault. So every one of the 35 loads lies in [0, len) of `buf`'s region, and C2's `buf ≠ null` is the
  precondition (a capability for `buf`).
- The VALUES of `adler` and `sum2` do not matter for safety. Their 64-bit arithmetic is `bits 64` (mod 2^64), so a layer op
  never faults. The NMAX bound is a correctness invariant, not a safety one.
- Per loop, one invariant: offset + remaining len = the original len, and remaining len ≥ 0. Inside NMAX's inner loop, also
  `n·16 ≤` remaining-before-subtraction. That is five invariants (one per loop), all linear.

## Options
- **A, by hand (sum_copy's method):** about 2,500 lines, 15–30 builds. Rejected as the default: it measures stamina, not the method.
- **B, a block stepper (DEFAULT):** one generic lemma for T's dispatcher shape. A block is straight-line `letOp`s and pure steps
  ending in a jump. It is safe from a state if every load in it is in bounds, and it steps to the jump's target with the state
  the block computes. Each block's obligation is then discharged by `simp` over the block's term with the region facts, and
  each loop by induction on its remaining length. Price: the lemma and its tactic about 300–500 lines. adler32_z on top of it
  is about 200–400 lines (31 blocks, 5 loop invariants). 10–20 builds at P2.
- **C, a verified VC generator over T's Code:** heavier. A function from Code to obligations, proved sound once. It is
  out of scope until B shows where simp stops.

## The control comes first
B is validated by REPRODUCING sum_copy's green triple with it, as a second proof beside Green.lean (never replacing it). If B
cannot do sum_copy at well under 269 lines, it will not do adler32_z, and the note is re-priced before any adler32_z proof.

## Default (taken unless a word comes)
Row 532 is the stepper, with sum_copy as its control, predictions first and red first. Row 530 (adler32_z on the stepper)
follows. A planted red arm (an off-by-one on `len`) is refuted at L2 as BF6 was.
**What would show this note wrong:** a safety obligation in adler32_z that needs a VALUE of `adler` or `sum2` (then safety is not
value-free and the invariants above are incomplete).
