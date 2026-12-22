# PREDICTIONS-CJSON-INV: the four loops' invariants of cJSON_Minify v1.7.10, tested by running before any is proved (row 919, for the new price)

Written 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, before the tool is run. No Lean.
PRICE-CJSON put the first risk at L2 S1: "where the loop invariant first meets the in-place shape". The SPEC (CjsonSpec.lean) has a mode for each of the term's four loops, so it proposes the
invariant itself. `tools/cjson_invariants.py` asks whether it is true, at every arrival at a loop header in T's interpreter's runs of the hardened term on the 13,124 inputs of the two native tables.

With s the string, w the write index and j the read index, at b3 (the outer loop, mode top), b15 (`//`, line), b23 (a block comment, block) and b32 (a string, str):
- **I1** 0 ≤ w ≤ j ≤ |s|. **I2** The cells from j on are the string's own and its NUL. **I3** `minify s` is the first w cells followed by what `mini` keeps of s from j on in the header's mode; both are `none` together.
- **I4** Since the arrival before, j went up, or the header went from b3 to an inner loop at the same j. So |s| - j, and the header where it is equal, count the runs down.

| id | prediction |
|---|---|
| IV1 | I1 to I4 hold at every arrival, on all 13,124 inputs, and each header is reached. |
| IV2 | A run ends stuck exactly where `minify` is `none` (3,440 and 367 inputs), and done elsewhere. |
| IV3 (it can fail) | Four wrong versions each fail somewhere: the block loop in the mode top; w < j; the cells from w on untouched; j goes up at every arrival. |

**If IV1 fails** at a header, the statement for that loop is wrong, and the new price says so. **What it cannot show:** how many builds the proof takes.
