# PREDICTIONS-CJSON-X86-S3-TEST: the first build of cJSON's x86 half, the one that can prove its price wrong (row 1053)

Written 2026-12-24 by the 369th vir head, on local branch `row1053`, before the build. The price is PRICE-CJSON Addendum 5: 13 to 28 builds for the x86 half of cJSON_Minify v1.7.10, with stage 3 at 4 to 9 of them,
and a stop after the first build if it goes against the price. This page pins what that first build is and what it is expected to say. **It is build 1 of at most 28.**
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**Read before this page was written,** so no prediction below is about it: the three probes of rows 1055, 1058 and 1060 and their three reads; the steppers of S2B/SrcRS, SrcRN, StepJ and StepJS; the stage-3 files
of the c-ares count and of musl's agent-written fix; L2's lemmas for blocks 13 and 39; the two blocks' terms and the node kinds of all 49, printed from T's term. No Lean was run by this head before the pin.

## What is built
Two new modules, in one call:
1. `Brownfield/S2B/SrcRK.lean`, written by `tools/mk_srcrk.py`: "in range by the number of steps", for any program. Its 27 declarations are cut from the three probes' texts, which have been built (bf-1394, bf-1399,
   bf-1406). New and never built: the four steppers `vstepKN`, `vstepKNJ`, `vstepKB`, `vstepKBJ`, which are the old ones with each rule's name changed to its counted twin's (18 renames, counted by the generator).
2. `Brownfield/S2B/SrcCjK.lean`, by hand: the statement `KI` (a block's entry has its heads in range for k steps, on every store with the region map, at every 0 ≤ into ≤ json ≤ L, the four flags free, L ≤ 2^60), and
   three block lemmas over it: `k48` (the return), `k39` (a copy: a load at json, a store at into, then block 40 at into + 1 and json + 1) and `k13` (a load at json + 1, a test with two exits). Each takes `KI k` of
   the blocks it jumps to and gives `KI (k + 1)` of its own. No cell is named.

## Predictions
| id | prediction |
|---|---|
| ST1 | The build ends `saltbuild EXIT=0`, with no error line in either order of Lean's error format. |
| ST2 | `k39` and `k13` are proved as the file has them at the pin: one run of `vrunKNJ` and one closing line each, with the bounds 0 ≤ into ≤ json ≤ L ≤ 2^60 in the context and nothing about a cell. Neither file sets `maxHeartbeats` or `maxRecDepth` or has a `sorry` (0 of each at the pin, counted). |
| ST3 | The ten `#print axioms` lines of the two files (seven and three) name no axiom but `propext`, `Classical.choice` and `Quot.sound`. |
| ST4 | The four new steppers need no edit: every renamed rule is found with the arguments that the old macro gave to its twin. |

## What the build decides
- **If ST1 and ST2 hold,** stage 3 goes on by this way: the other 46 blocks by a generator that reads each jump from T's term, the family over all 49 by `srcR_family`, `SrcInRange` of the closed instance, a red.
- **If a block passes the heartbeat limit, or a range condition does not close** (a goal is left after the run, or a closing line is refused for an index bound), the price is wrong where it says 4 to 9: stage 3 goes
  back to the rule's 6 to 40, and what is left is the way with the cells known. The work stops there and the row goes back as a question.
- **A failure of another kind** (a name, a form of a rule that the renamed macro does not find, a slip of the file) is said as such, with ST1 or ST4 false; it is mended and built again, and each such build counts
  among the 28.

## What would show this page wrong
A green build of a statement that says less than it seems to. `KI` asks its bounds of the state and nothing of the store but its region map; `RN k` is the probe's definition, and `srcR_of_all` (built, bf-1394) is what
ties it to `SrcInRange`. Neither is tied to cJSON's closed instance by this build: that is the end of stage 3, not its first build.

## Limits
- Two blocks of 49. The other kinds (a guard on a flag, the entry, the blocks that only jump) are lighter by their node counts, and that is a count, not a build.
- The heartbeats that the two lemmas use are not predicted; they are measured after the build.
- No red in this build. The red file of stage 3 is priced on its own.
