# RESULTS-CJSON-X86-S3-TEST: the first build of cJSON's x86 half holds; stage 3 goes on by the number of steps (row 1053)

2026-12-24, the 369th vir head, local branch `row1053`. Predictions pinned at dab1a262 (PREDICTIONS-CJSON-X86-S3-TEST) before the build. **One build, bf-1559, `saltbuild EXIT=0` at the first try. It is build 1 of at most 28.**
*Note of 2026-12-24, before this branch was published: `dab1a262` is commit `79cbf3a3269f` of this history (the same change to the same files, equal by `git patch-id --stable`, with the same message). The page wrote the name that the commit had before the branch was carried onto a later base; that name is in no published history. In this history too, each pin is committed before the results that score it.*
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**What is proved, and of what.** For T's hardened term of cJSON_Minify v1.7.10, on every store with the region map R, where R has the region at p with L ≤ 2^60 cells, at every 0 ≤ into ≤ json ≤ L and any four flags:
if the blocks that a block jumps to have their heads in range for k steps, the block has them for k + 1. That is proved for three blocks of 49: 48 (the return), 39 (a copy) and 13 (a test with two exits).
**It is not yet a statement about a run of the program:** the other 46 blocks and the induction over k are stage 3's next build.

## Scores
| id | verdict | measured |
|---|---|---|
| ST1 | **HOLDS** | bf-1559: `saltbuild EXIT=0`; error lines in either order of Lean's format 0, the word "error" 0 times in the log; `saltbuild COUNTS err=0` |
| ST2 | **HOLDS** | the two files are the pinned ones (no edit between dab1a262 and the build); `maxHeartbeats`, `maxRecDepth`, `sorry`: 0 of each in both |
| ST3 | **HOLDS** | ten lines, each `[propext, Classical.choice, Quot.sound]` |
| ST4 | **HOLDS** | no macro was edited; `k39` walks its two loads, the poison statement, the probe at into, the store and the jump by `vrunKNJ` alone, `k13` its load, the poison statement and the split |

The two modules took 6.1 s and 30 s once their imports were replayed. The log's four warnings in these files are three unused `simp` arguments in texts cut from the probes, and the two section hypotheses that `k48` does not use.

## What it says about the price
PRICE-CJSON Addendum 5 named this build as the first that could prove the price wrong: a block past the heartbeat limit, or a range condition that does not close. Neither happened, with the two index bounds
in the context and no cell known. So the second way of row 1055 stands for the two heaviest kinds of block, and the three rules "with the cells known" are not needed for them. Stage 3 stays at 4 to 9 builds; one is spent.

## Limits
- Three blocks of 49. A block of another kind can still fail: a guard on a flag (17, 27, 34), the entry's constant test, a flag that a jump negates (26), the store without a probe (47).
- The heartbeats of `k39` and `k13` were not measured: the build ran under the default limit and that is all it says.
- No red. A statement that is green and says too little is what the red file of stage 3 is for; nothing here ties `KI` to the closed instance.
- The steppers `vstepKB` and `vstepKBJ` were built and not used.
