# PREDICTIONS-CJSON-X86-S3: stage 3 of cJSON's x86 half, all 49 blocks and the induction, in one generated file (row 1053)

Written 2026-12-24 by the 369th vir head, on local branch `row1053`, before the build. Build 1 (RESULTS-CJSON-X86-S3-TEST) held for blocks 48, 39 and 13. **This is build 2 of at most 28**; stage 3 is priced at 4 to 9.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**Read before this page was written:** build 1's log; the jumps of all 48 tested blocks, printed by the generator from T's term (67 edges, the price's count; the index slots are w, j, w + 1, j + 1, j + 2 and 0, and no other).
No block but 48, 39 and 13 has been elaborated with the counted rules.

## What is built
`Brownfield/S2B/SrcCj.lean`, written whole by `tools/mk_cjson_s3k.py`, over build 1's two modules, which are not edited:
- `b0` to `b47`, one lemma for each tested block, all with ONE statement: from the family at k (`∀ n w j flags, n ≤ 48 → KI … k n w j flags`) to the block's own `KI … (k + 1)`. One proof text for all, but for the jumps:
  the walk by `vrunKNJ`, then each jump closed at the tag and the two index slots that the generator read, the flags left to the elaborator.
- `kAll`, the induction over k, by a match on the 49 tags; `cj_srcInRange`: `SrcInRange (eCl p, σ)` on every store in which the region at p has L ≤ 2^60 cells.

## Predictions
| id | prediction |
|---|---|
| S1 | The build ends `saltbuild EXIT=0` with no error line, the file as the generator wrote it. |
| S2 | No `maxHeartbeats`, `maxRecDepth` or `sorry` in the file (0 of each at the pin, counted). |
| S3 | `kAll` and `cj_srcInRange` are on `propext`, `Classical.choice` and `Quot.sound` and no other axiom. |
| S4 | `cj_srcInRange` has the form of the c-ares count's `cares_count_cvj_srcInRange`: its premises are the region's length and L ≤ 2^60, and nothing about a cell, the text or the flags. |

## Where I expect it to fail, if it does
Named before the build, so that a red there is no surprise and a red elsewhere is one:
1. **Blocks 16 and 33** jump with a flag that is the negation of a test on a loaded byte (block 25 hands such a test's result on as it is). `jS` takes the state apart and gives that slot to `inR_not_const`; if the slot has another shape when the jump is reached, the simplifier meets the byte's payload (the kind of bf-262 and bf-263).
2. **Block 26** negates a flag of the state; **block 47** stores with no probe before it; **blocks 17, 27, 34** test a flag; **block 0** tests a constant. None of these kinds was in build 1.
3. **`kAll`'s match on 49 numerals** is of a size that this layer has not elaborated in a tactic block.
4. **Blocks 29, 5, 7, 9, 11, 18, 28** move json with the probe's load as the only source of the bound; if a guard is split and not decided there, the arm without the probe has no bound and the jump's `omega` fails.

## What the build decides
- **Green:** stage 3 is done but for its red file, in 2 builds of the 4 to 9. Next are S12 (typing, statics, transfer), then X1 and X2.
- **A heartbeat timeout in a block, or a bound that does not close:** the stop rule of the row. With 3 blocks green the question is then which kind of block failed, and it is put before any re-pricing.
- **A failure of the kinds 1 to 3 above, or a slip:** mended in the generator, built again, each build counted.

## Limits
- `cj_srcInRange`'s premises are not shown to hold of a store here; the witness stage does that.
- No red in this build.
