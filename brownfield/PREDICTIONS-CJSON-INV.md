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

## Addendum 1 (2026-12-21, after the first run; the corrected statements are pinned before the second)
The first run (the tool at a53e1c5f, 18 s): I2 and I3 never fail, IV2 holds (9,317 done, 3,807 stuck). **IV1 is FALSE and IV3 is FALSE.** Three things were wrong, all in my statements and none in the term:
- **I1 fails at 3,373 arrivals,** and 3,373 is the number of inputs with a string that is not closed. There the C copies the NUL and comes back to the outer loop with j = |s| + 1, one before the fault.
  So j ≤ |s| needs the premise that the text is closed.
- **I4 fails at 1,013.** From the loop of a `//` comment the way back to b3 is at the same j, the newline or the NUL, which that loop leaves. What goes up is j from one b3 to the next, and inside one inner loop.
- **W3, "the cells from w on are untouched", was written as a wrong version, and it is true.** It is stronger than I2, and it is what a proof needs: at the end the cells between the kept bytes and
  j are still the old ones, and SPEC's `region` says so. I2 alone would not give it.

The statements now: **J1** 0 ≤ w ≤ j ≤ |s| where `minify s` is not `none`, and j ≤ |s| + 1 in any case. **J2** The cells from w on are the old ones. **J3** as I3. **J4** j goes up from each b3 to the next; inside an inner loop from
each arrival to the next, by 1 (b15, b23) or by 1 or 2 (b32); and the first arrival at b15 or b23 is at b3's j, at b32 one further.

| id | prediction |
|---|---|
| IV4 | J1 to J4 hold at every arrival on all 13,124 inputs. |
| IV5 (it can fail) | Five wrong versions each fail somewhere: W1, W2 and W4 as before; W3 now with the cells from w - 1 on; W5, J1 without its premise, at 3,373 arrivals. |
