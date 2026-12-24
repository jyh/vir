# RESULTS-CJSON-S2: the three inner loops of cJSON_Minify v1.7.10, in nine step lemmas (row 1048, L2 S2)

Scored 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-S2 (bd9d93e6; Addendum 1 at ed0bf603). Three builds: bf-1379 red, bf-1380 green, bf-1381 the reds. With S1 the row has used 6.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**In one line:** for the `//` comment, the block comment and the string, and for each way the text can go on, the statement at the loop's header follows from the statement at a shorter text or at the outer loop; the outer loop and the
induction that puts them together are not done, so the claim is not proved *[row 1049: both are done, RESULTS-CJSON-S3.md and RESULTS-CJSON-S4.md]*.

| `//` (b15) | block comment (b23) | string (b32) |
|---|---|---|
| `line_step`, `line_nl`, `line_nil` | `block_step`, `block_star`, `block_end` | `str_step`, `str_esc`, `str_end` |

| id | verdict | measured |
|---|---|---|
| SK1 | **HOLDS** | bf-1380 `saltbuild EXIT=0`, the second build; the nine names on propext, Classical.choice, Quot.sound |
| SK2 | **HOLDS** | no statement of the nine changed between the builds; `line_nil` does not need `Text s` |
| SK3 | **HOLDS** | the paths in the file are the design's; a block entered out of turn would have failed at its `goC` |
| SK4 | **HOLDS in part** | `rdS` and the store in `str_esc` did fail first, as said; so did three lengths of lists with numerals in them, which it did not say |
| SK5 | **HOLDS** | bf-1381 `saltbuild EXIT=1`, 4 errors, at 14, 18, 22 and 29 |

**Why no loop needed an induction.** `mini` reads one byte for each step, and T's term passes one header for each step. So a loop is one lemma for each case, and the induction over the text can be made once, over all modes, at the end.
The c-ares whole's S3, where the price's ceiling comes from, proved its loops one by one.

**What it is not.** No theorem about a run. The text's end inside a block comment or a string has no lemma, because there `mini` is `none` and the statement asks for nothing. T's term, not the C.

**Read by a non-author the same day (row 1047, the 316th head): it holds.** The nine lemmas cover every text at which `mini` is not `none` in the modes line, block and str; the texts with no lemma (the empty text, `*` alone in a block comment, a
backslash alone in a string) are those where it is.
