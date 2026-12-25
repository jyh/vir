# RESULTS-CJSON-X86-S3: on a buffer of at most 2^60 cells, every state that cJSON_Minify's term reaches has its numbers in range; stage 3 in three builds, its red file still owed (row 1053)

2026-12-24, the 369th vir head, local branch `row1053`. Predictions pinned at ff87bb65 (PREDICTIONS-CJSON-X86-S3) before build 2. **Builds 2 and 3 of at most 28: bf-1560 `EXIT=1` (a name), bf-1561 `EXIT=0`.**
*Note of 2026-12-24, before this branch was published: `ff87bb65` is commit `959053b94377` of this history; `18b8f0a9` is commit `cf82686a5817` of this history (each the same change to the same files, equal by `git patch-id --stable`, with the same message). The page wrote the name that the commit had before the branch was carried onto a later base; that name is in no published history. In this history too, each pin is committed before the results that score it.*
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**What is proved.** `cj_srcInRange (p : Int) (L : Nat) (σ : Store) (hf : σ.R.lookup p = some L) (hL : L ≤ 2 ^ 60) : SrcInRange (eCl p, σ)`. In words: take T's hardened term of cJSON_Minify v1.7.10 at json's capability,
and any store in which the region at p has L cells, L at most 2^60. Then at every state that a run from there reaches, the atoms that the next step evaluates are in the range of a machine word.
**What it does not say:** that the run returns, or that it does not fault (on an open text it faults: RESULTS-CJSON-DOMAIN); anything about the bytes; that a store with these premises exists. It is what
the compiler's theorems ask about the range of the source's numbers; what they ask about its types is the next stage.

## Scores
| id | verdict | measured |
|---|---|---|
| S1 | **FALSE at the pinned file, by a name; it holds at the mended one** | bf-1560: `EXIT=1`, four errors, at the four arms of `kAll`'s match that name `b1` to `b4`: the induction bound its flags by those names and hid the four block lemmas. No block lemma has an error in that log. The generator now binds the flags as c1 to c4 (18b8f0a9; the regenerated file differs in `kAll` alone, 53 lines). bf-1561: `EXIT=0`, 0 error lines in either order |
| S2 | **HOLDS** | `maxHeartbeats`, `maxRecDepth`, `sorry`: 0 of each |
| S3 | **HOLDS** | bf-1561: `kAll` and `cj_srcInRange` each on `[propext, Classical.choice, Quot.sound]` (bf-1560 printed `sorryAx` for both, as a red must) |
| S4 | **HOLDS** | the two statements side by side: an address, a length, a store, the region's length there, the length ≤ 2^60, and `SrcInRange` of the closed instance. Nothing about a cell, the text or the flags |

**The four places named before the build:** none failed. Blocks 16 and 33 (a negated test as a flag), 26, 47, the three guards on a flag, the entry's constant test and the seven blocks that move json behind a probe all
elaborated at their first build, and so did the match on 49 numerals. The slip was in a place that the page did not name.

The file took 152 s in bf-1560 and 49 s in bf-1561; the logs do not say why the two differ. Its 18 warnings are section hypotheses that a block without a load does not use.

## How it is proved, against what the pages said
- One statement for all blocks, `KI`: 0 ≤ into ≤ json ≤ L, the flags free, on every store with the region map. 48 lemmas with one proof text (`vrunKNJ`, then each jump at the tag and the two index slots that the generator read from T's term; 67 jumps), `k48` for the return.
- The induction is over the number of steps alone (`kAll`), then `srcR_of_all`. **`srcR_family` is not used:** the pages of rows 1055 and 1058 and build 1's page said the family would go by it; a plain induction on k over the 49 tags says the same and needs no index type.
- No cell is named, no measure, no order of the blocks. The cycle of 17 blocks on which no index moves is passed like any other.
- **Of PRICE-CJSON Addendum 5:** "the three rules with the cells known" and "a copy of the 38" were not needed. Stage 3 was priced at 4 to 9 builds; 3 are spent and the red file is owed, so it ends at 4 if the red is one build.

## Limits
- **No red yet.** Nothing here shows that the statement would fail for a term that leaves the range. The red file is the next build: a block's lemma with one bound taken away, and the count.
  **Since build 4 (bf-1562) there is one:** RESULTS-CJSON-X86-S3-REDS, for block 39's lemma alone; T's term is not changed there.
- The premises are not shown to hold of a store; the witness stage has that.
- The heartbeats of the block lemmas were not measured; every lemma of the two files builds under the default limit.
- The generator has no compare mode. That the committed file is what it writes was seen once, by the diff after the mend.
