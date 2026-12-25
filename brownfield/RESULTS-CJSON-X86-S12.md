# RESULTS-CJSON-X86-S12: cJSON_Minify's term is typed, meets the compiler's static premises, and L2's claim holds of the typed instance; one build (row 1053)

2026-12-24, the 371st vir head, local branch `row1053`. Predictions pinned at 658ad2a4 (PREDICTIONS-CJSON-X86-S12) before the build. **Build 5 of at most 28: bf-1563, `saltbuild EXIT=0`.**
*Note of 2026-12-24, before this branch was published: `658ad2a4` is commit `ba23d89a8d9e` of this history (the same change to the same files, equal by `git patch-id --stable`, with the same message). The page wrote the name that the commit had before the branch was carried onto a later base; that name is in no published history. In this history too, each pin is committed before the results that score it.*
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**What is proved,** each for T's hardened term of cJSON_Minify v1.7.10 with its binders annotated again (`eTyCj`):
- `cj_typedB`: it has a typing derivation at `bits 32` in a context of one capability.
- `cj_compile_noovf`: the compiler's S1∘S2 theorem applies to it. For a store that is well formed, placed, with its cells in range, and in which json's region has Ln cells, every run of the typed instance that returns is matched by a run of the word program that ends, with a related value, IF every state of the source run has its numbers in range.
- `cj_srcInRange_typed`: that premise holds when Ln ≤ 2^60 (stage 3's theorem, carried to the typed instance).
- `cj_value_typed`: for a closed text s (every byte 1 to 255) for which the SPEC has an answer `out`, in a buffer of |s| + 1 cells: a run of the typed instance that returns, returns 0 and leaves the SPEC's buffer.

**What it does not say:** anything about x86 or about the memory that compiled code leaves (the word program's result is a value); that a run returns (L2's `cj_total` says so of the untyped term; the total form is a later stage); that a store with these premises exists. The two theorems about a store's size and about a closed text are not yet joined: one has `Ln`, the other |s| + 1.

## Scores
| id | verdict | measured |
|---|---|---|
| T1 | **HOLDS** | bf-1563: `EXIT=0`, 0 error lines in either order (and 0 lines with the word), five `Built` lines |
| T2 | **HOLDS** | 19 own lines (8, 5, 1, 4, 1). 16 read `[propext]`; `cj_compile_noovf`, `cj_value_typed` and `cj_srcInRange_typed` read `[propext, Classical.choice, Quot.sound]` |
| T3 | **HOLDS** | the files are what the tool wrote (byte-equal to a run into an empty folder, before the commit); `sorry` 0, `maxHeartbeats` 0, `maxRecDepth` 14 lines (8, 3, 0, 3, 0) |
| T4 | **HOLDS** | 19 s, 8.6 s, 3.3 s, 27 s, 2.3 s |
| T5 | **HOLDS** | `ctlCj_nostore : … = false` and `ownCj_untracked : … = true` both elaborate |

**The four places named before the build:** none failed. `inferA` typed the state tuple with its four flags, the seven `not` were typed by the table of primitives, `cj_hT` closed by `decide`, and `cj_claim` applied.
One warning in the five files: StaticsCj 28:21, the template's `<;>` over one case (the count's own text has it too).

## Against the price
PRICE-CJSON Addendum 5 priced this stage at 2 to 4 builds. One is spent; the red file is the next (PREDICTIONS-CJSON-X86-S12-REDS), so it ends at 2 if the red is one build. Row 1053 stands at 5 of at most 28.

## Limits
- **No red in this build.** The checker's four controls are in TypedCj (`false` for the unannotated term, for another result type, for crc32's checker; `true` with the mask off). Nothing in bf-1563 shows that `cj_value_typed` would fail with another post.
  **Since build 6 (bf-1564) there is one:** RESULTS-CJSON-X86-S12-REDS, two false posts red and the theorem's own text green.
- **`ownCj_untracked` says that the mask is never read.** The typing derivation says nothing about who owns the buffer.
- `tools/prebuild.py` was REFUSED at `generated` before the build, by five modes that are about later stages' files (the predictions page has them). Until those files exist that check reads "5 not rc 0" on this branch.
- The tool has no mode that compares a written file with what it writes.
- Read by its author alone.
