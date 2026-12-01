# STATUS-vir row 521, step 3e: the exact count from the LIST of sizes — predictions, pinned BEFORE the build

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. What came before:
- The bound route (PREDICTIONS-TARGET-B6) failed twice at one lemma. In both bf-073 and bf-074, `blen0_le15`'s `split` over
  x86lean's 113-constructor `Op` reached maxRecDepth, even with the option raised to 100000 on that lemma. This is a second
  same-direction failure, so that lemma is dropped, not revised.
- FS2 held: `len_u` = 94 by `rfl` at a free a.
- **The library is RED at 9b2600a (bf-074)** until this step.

What is measured: at a free a, `#reduce` gives the per-instruction sizes as a list of 94 small numerals (bf-071, FP5). Small values
close by `rfl` at a free a: needW 5, stubHead's 35, length 94. So this step asks the elaborator for a LIST equation, elementwise
small numerals, and then sums a CLOSED list. It never asks for 1274 against a term with a free variable. **When this file is
committed, the build file does not exist.** The writer is also the builder.

## The build (one build of the library, Brownfield.X86Concrete)
- `sizes_u (a) : (allCode (Cu a) …).map (S3.AI.size (Cu a)) = L94 := rfl`. L94 is the list bf-071 printed at a free a. It is
  WRITTEN BY A SCRIPT from the committed log bf-071.log, never typed by hand (IDIOM 1).
- `bytes_u (a) : bytes … = 1274`: unfold `bytes` to the sum of the map, rewrite by `sizes_u`, then `decide` on the closed sum.
- `u32_add_x86_concrete` on `bytes_u` and `hcanon_u`, the a = 5 route's own lemma. The B6 bound lemmas (`blen0_le15`,
  `size_le15`, `bytes_le15`, `bytes_u_le`, `hcanon_le`) leave the library and stay in attempts/ConcreteEveryA3.lean as a record.
  `len_u` stays.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| FL1 | `sizes_u` closes by `rfl` at a free a, at the default limits. | the bf log | a timeout or an error | blind, moderate confidence |
| FL2 | `bytes_u` closes. `u32_add_x86_concrete` closes, and its printed statement keeps exactly `ha`, hD, hrip, hs and hev. Axioms are at most propext, Classical.choice and Quot.sound. The library builds EXIT=0. | the bf log | any error, another hypothesis, or another axiom | blind |
| FL3 | 1 build. | `saltbuild EXIT=` | more than 1 | blind |

If FL1 fails, the library is reverted to bf-069's green content for X86Concrete.lean, and the every-a theorem goes to another head.

**What would show this file wrong:** a row edited after the build file is committed.
