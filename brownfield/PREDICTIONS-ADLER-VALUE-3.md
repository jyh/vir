# STATUS-vir row 534, stage 3: adler32_z's VALUE through NMAX's two loops — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, at PRICE-ADLER-VALUE's stage 3 ("NMAX's two loops,
where the DO16 risk is measured"), after stages 1 and 2 (d7b8ece). **When this file is committed, no stage-3 proof or mutant is in
the tree.** The writer is also the builder.

## The path (IR: while.cond30 … do.end)
- Block 16, `while (len >= NMAX)`: on false, to 21 (stage 4's tail).
- Block 17: `len -= 5552; n = 347`.
- Block 18, DO16: 16 loads at o+0 … o+15. Each is `adler += buf[i]; sum2 += adler`, then `buf += 16`.
- Block 19: `while (--n)`, back to 18 or on to 20.
- Block 20: `adler %= BASE; sum2 %= BASE` (two urems), then back to 16.

## The design
- **A congruence invariant since the last reduction** (`InvV f b a0 b0 js j ad s2`; js is the byte count at the last MOD, and
  j the byte count now):
  - `ad ≡ a0 + sumA f b j` and `s2 ≡ b0 + sumB a0 f b j` (mod 65521);
  - two linear bounds in the bytes since the reduction, `ad ≤ 65535 + 255 (j − js)` and `s2 ≤ 65535 + 2,000,000 (j − js)`.
  - It holds at entry with js = j = 0 for ANY adler (a0, b0 ≤ 65535).
- **`inv_step`:** one byte step preserves it while `j < js + 7000`. Above that the s2 bound's slack, 2,000,000 − 65535 − 255·(m+1),
  runs out at m + 1 = 7586, and NMAX = 5552 keeps m ≤ 5551.
- **`inv_mod`:** the two urems reset js to j, with both values < 65521.
- **DO16 is 16 applications of inv_step,** by `repeat (refine inv_step …)`, through the term's nested adds. There is no 16-byte
  lemma.
- **Lemmas:** `x18` (the inner `do`, induction on n, with the block-16 triple for this la as a hypothesis, as safety's b18) and
  `x16` (the outer loop, strong induction on la). x16 takes block 21's triple as a hypothesis `H21`; stage 4 proves H21. At block
  16 the invariant carries "reduced, or la ≥ 16", so that a `la = 0` exit is known to be reduced.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| VC1 | **The DO16 risk does not materialize:** the inner `do`'s 16-load trip closes by 16 applications of the ONE-byte `inv_step` (a `repeat`), at the default limits, with no 16-byte lemma and no `set_option`. | the file; `grep -c set_option`; the bf log | a DO16-specific lemma, a raised limit, or a timeout | blind |
| VC2 | `x16` (blocks 16-20, both loops) closes on [propext, Classical.choice, Quot.sound], with NO hypothesis on adler beyond the invariant at entry (which any a0, b0 ≤ 65535 meets), and the block-21 continuation as its only other premise. | the axiom print; the statement | another hypothesis, or a fourth axiom | blind |
| VC3 | GreenAdlerV3.lean is ≤ 220 lines. AdlerSpec, StepperV and the stage-1/2 files are unchanged. | `wc -l`; `git diff --stat` | > 220, or an edit to those files | blind |
| VC4 | **The red (M5, a one-line sed):** `inv_step`'s side condition `j < js + 7000` relaxed to `j < js + 8000` fails ONLY inside inv_step, at its s2-bound conjunct (the slack runs out at 7586). Its callers prove the relaxed condition. | the mutant's bf log | a green mutant, or an error elsewhere | blind |
| VC5 | At most 12 builds for the stage, all P2, each on committed sources, each log gated on 0 home-path hits. | the logs; git log order | more than 12, or a build on uncommitted sources | blind |

**What it tests:** whether the price's named risk (DO16: 16 value steps per trip, and omega's problem size) is real on this
stepper, and whether a congruence invariant carries a loop with a MOD inside it.

**What would show this file wrong:** a row edited after a stage-3 proof file is committed.
