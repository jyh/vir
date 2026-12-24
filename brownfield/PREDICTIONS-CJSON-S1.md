# PREDICTIONS-CJSON-S1: the statement layer of cJSON_Minify v1.7.10 over T's hardened term (row 1048, L2 S1)

Written 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, before any build below. The objects are committed with this page. The row is bounded: L2 S1 and S2, 6 to 10 builds, then a stop and a new price.
**DECLARED** (row 910): T reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.

## The objects
`Brownfield/GreenCjJ.lean`, by hand; what is typed in it is checked by `rfl` against T's term (the chain, the default, the state, the closed instance).
- **`CjClaim`:** for every text s (bytes 1 to 255) with `minify s = some out`, and every base p, from a buffer of |s| + 1 cells that holds s and its NUL, the closed term returns 0 and leaves `CJM.region s out`. It is stated,
  not proved.
- **`Hdr p s out n m`:** the loop statement at header n in mode m, J1 to J3 of PREDICTIONS-CJSON-INV as they were tested.
- **`cur_read`, `cur_store`, `cur_end`:** the in-place writer in three lemmas on lists. A read at or behind the write index sees the old text; a store at it keeps one byte more; the last store, the NUL, makes the SPEC's buffer.
- Blocks 0 with 2, 3, 47, 48; `top_nil`, the way out at the NUL; and `claim_of_top`: the claim follows from `Hdr … 3 .top` alone, so S2 and S3 owe that and nothing else.
- `{"a" : 1}`: a store that meets the claim's precondition, and the term's run from it, which ends with the post's cells. So the claim is about something, and is not contradicted there.

`attempts/GreenCjJRed.lean`: four that must be refused.

## Predictions
| id | prediction |
|---|---|
| SJ1 | `Brownfield.GreenCjJ` builds, `saltbuild EXIT=0`, within 3 builds; its 12 printed names rest on propext, Classical.choice and Quot.sound at most. |
| SJ2 | No premise is added to any statement on the way to green. A change of a proof is not a change of a statement. |
| SJ3 (it can fail) | The red file: `saltbuild EXIT=1` with exactly 4 errors, at lines 19 (no byte fact), 24 (no bound on the write index), 29 (no last NUL) and 34 (a cleared cell). |
| SJ4 | If the green file fails first, it fails in `cur_store` (index arithmetic on lists) or in `c3` (the read-back of the test), not in a `rfl` of the skeleton. |

*bf-1376 (red, 3 errors): a parenthesis missing in `sC` (the parser went on without it), a length that `omega` did not have in `pre_D3`, and one that says something. **The stepper stopped at the store in block 47: the layer has no rule for a
store into a lone region.** Every program before this one stores into the right one of two. `st1` is added in the file, from `stR` and an empty left part, as `ld1` is for loads; `vrunC` is the stepper with it. SJ4 is false: none of the
three is where it said. No statement has changed.*

*Row 1047 (the non-author read, the same day): "the closed term returns 0 and leaves" above says more than `CjClaim` does. `Triple` is partial: no run faults, and a run that returns gives 0 and leaves the buffer. The pinned text is left as it was.*
