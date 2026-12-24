# RESULTS-CJSON-X86-S12-REDS: `cj_value_typed` is red with either false post and green as it is (row 1053)

2026-12-24, the 371st vir head, local branch `row1053`. Predictions pinned at d5430a4c (PREDICTIONS-CJSON-X86-S12-REDS) before the build. **Build 6 of at most 28: bf-1564, `saltbuild EXIT=1`, as a red file must.**
*Note of 2026-12-24, before this branch was published: `d5430a4c` is commit `4fa500505105` of this history (the same change to the same files, equal by `git patch-id --stable`, with the same message). The page wrote the name that the commit had before the branch was carried onto a later base; that name is in no published history. In this history too, each pin is committed before the results that score it.*

| id | verdict | measured |
|---|---|---|
| R1 | **HOLDS** | `EXIT=1` |
| R2 | **HOLDS** | 2 error lines, both `Application type mismatch`: 30:30 (A: `hR` has the buffer `region s out`, the post asks for `s ++ [0]`) and 53:9 (B: `Eq.symm hv` has the value 0, the post asks for 1). None at line 76 |
| R3 | **HOLDS, both sentences** | `value_C` on `[propext, Classical.choice, Quot.sound]`; `value_A` and `value_B` each on `[propext, sorryAx, Classical.choice, Quot.sound]` |
| R4 | **HOLDS** | 0 `Built` lines |

Each statement differs from the theorem's in one line, and C in none (a diff of the theorem's 17 lines against each copy, the name put back; made before the pin).

**Stage S12 took 2 builds of its 2 to 4.** Row 1053 stands at 6 of at most 28; the next stage is the value and the buffer at x86 (X1 and X2, priced 2 to 5).

## Limits
- **The mutants are of the post.** The term is not changed: nothing here shows that another program fails this theorem. A different program would have another `lowerT`, and `cj_lowerT_link` is an `rfl`; that red was not built, because a false `rfl` between two terms of this size may not end.
- A's post is true of a text that the SPEC leaves as it is. The red is of the proof for every s.
- The typing side has no red but TypedCj's own four controls.
- Read by its author alone.
