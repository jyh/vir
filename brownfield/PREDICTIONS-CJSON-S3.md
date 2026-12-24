# PREDICTIONS-CJSON-S3: the outer loop of cJSON_Minify v1.7.10, in step lemmas (row 1049, L2 S3)

Written 2026-12-21 by the 316th vir head, on local branch `brownfield-cjson`, after S2 (RESULTS-CJSON-S2) and its non-author read (row 1047), before any build below. The object is committed with this page. The row is
bounded: S3 and S4 in 8 builds at most, then a stop before x86.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

## The object
`Brownfield/GreenCjJ3.lean`, by hand, after DESIGN-CJSON-L2's last rows, with one change: every block has a lemma of its own, and a way through the loop is made by putting them together. In S2 a block that lies on several ways was run once for each of
them; here a plain byte's way has 9 to 11 blocks before the common way back, and most of them are on every way.

| the text begins with | lemma | what it asks for |
|---|---|---|
| the NUL | `top_end` | nothing |
| 32, 9, 13, 10 | `top_white` | the top at the shorter text |
| `//` | `top_line` | the header of the `//` comment at the SAME text |
| a slash and a star | `top_block` | the header of the block comment at the SAME text |
| 34 | `top_quote` | the string at the shorter text |
| any other byte; a slash with neither behind it | `top_plain` | the top at the shorter text |

Six conditions on the text, no two together, and one of them always holds: that is what S4's induction has to use.

## Predictions
| id | prediction |
|---|---|
| CL1 | `Brownfield.GreenCjJ3` builds, `saltbuild EXIT=0`, within 3 builds; the 11 printed names rest on propext, Classical.choice and Quot.sound at most. |
| CL2 | No declaration passes the heartbeat limit; no `set_option` is added. |
| CL3 | On the way to green no block lemma's statement changes: the blocks' targets, their constants and which cell they read are read from the term and are right the first time. |
| CL4 | If a part fails first, it is in part 3 (a cast, a length, or the cell behind the read index at the end of the text), and not in a block. |
| CL5 (it can fail) | A red file, written when this one is green: a vertical tab taken for white space, a `//` taken for a plain slash, a string entered in the mode top, and block 13 read as the test for a star. |

*bf-1382 (red, 9 errors, one cause): in each of the nine tests the way for "it is not that byte" asked Lean for a `Decidable` instance before the widths of the bit vectors were numbers; S2 writes it the other way round, and so does this file now.
CL4 is false: it failed in the blocks. No statement has changed, and all of part 3 passed at the first build.*

## Addendum 1 (after bf-1383, which is green; before the red file is built)
`attempts/GreenCjJ3Red.lean`, bf-1385: `saltbuild EXIT=1` with exactly 4 errors. KS1 (a vertical tab), line 14, "`decide` proved that the proposition … is false". KS2 (`//` as a plain slash), line 18, the same. KS3 (a string read in the
mode top), line 22, a type mismatch. KS4 (block 13 asked for a star), line 29, a type mismatch.
