# PREDICTIONS-CJSON-S2: the three inner loops of cJSON_Minify v1.7.10, in step lemmas (row 1048, L2 S2)

Written 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, after S1 (RESULTS-CJSON-S1) and before any build below. The objects are committed with this page. 3 of the row's 6 to 10 builds are spent.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

## The object
`Brownfield/GreenCjJ2.lean`, by hand, after DESIGN-CJSON-L2: for each inner loop and each way the text can begin, one lemma that takes the header's statement at the shorter text to the header's statement here.

| `//` (b15) | block comment (b23) | string (b32) |
|---|---|---|
| `line_step`, `line_nl`, `line_nil` | `block_step`, `block_star`, `block_end` | `str_step`, `str_esc`, `str_end` |

Where the text ends inside a block comment or a string `mini` is `none` and `At` asks for nothing, so there is no lemma for it: that is the domain, and it is where RefuteCjson has the two CVEs.

## Predictions
| id | prediction |
|---|---|
| SK1 | `Brownfield.GreenCjJ2` builds, `saltbuild EXIT=0`, within 4 builds; the nine names rest on propext, Classical.choice and Quot.sound at most. |
| SK2 | No lemma gains a premise on the way to green beyond those in the table's order: `Text s`, the byte's own conditions, and the statement at the shorter text. |
| SK3 | The block paths are as DESIGN-CJSON-L2 has them: no block outside its column is entered. |
| SK4 | If a part fails first it is the read-back of a test (`rdS`'s instances meeting the stepper's form of the constant), or the store in `str_esc`, where the second byte is read through the first store. |
| SK5 (it can fail) | A red file, written when this one is green: `block_end` without the slash, `str_esc` without the second byte's bound, `line_step` at a newline. |

*bf-1379 (red, 11 errors, 4 causes): a width not written in `rdS` (and with it its six instances), a length of a list with numerals in it that was elaborated too late (three places), and the last jump of `strEscB`: the stepper's `simp` rewrites the
value of the first store, and the fact about the second byte no longer matches. Block 37 has a lemma of its own now, `c37`, over any cells. No statement of the nine has changed. SK4 named `rdS` and that store.*

## Addendum 1 (after bf-1380, which is green; before the red file is built)
`attempts/GreenCjJ2Red.lean`, bf-1381: `saltbuild EXIT=1` with exactly 4 errors. KR1 (a dot for the slash), line 14, a type mismatch. KR2 (`line_step` at a newline), line 18, "`decide` proved that the proposition 10 ≠ 10 is false".
KR3 (`str_step` at a backslash), line 22, the same of 92 ≠ 92. KR4 (`strEscB` with the read index at the last cell), line 29, `omega`.
