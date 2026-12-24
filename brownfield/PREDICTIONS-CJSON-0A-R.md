# PREDICTIONS-CJSON-0A-R: T's hardened term of cJSON_Minify v1.7.10 in Lean, and its two CVEs refuted there (row 919, stages 0A and R)

Written 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`, after stage SPEC (PREDICTIONS-CJSON-SPEC: CS1 to CS5 hold) and before any build below. The objects are committed with this page.
**DECLARED** (row 910): T reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.

## The objects
- `tools/mk_cjson_0a_r.py` writes `Brownfield/CjsonJProbe.lean` and `Brownfield/CjsonWit.lean`. It refuses unless T writes `TL_cjson_minify_mcvj.lean` (67,076 B, sha256/12 26a975fdaac7) again byte for
  byte, and unless T's outcome at each witness is the C's in the native table.
- `Brownfield/RefuteCjson.lean`, by hand after RefuteDnExpand: one region instead of two. T's own interpreter, from the same buffers:

| | string | T | the C |
|---|---|---|---|
| D1 | `"\` | stuck at step 570, the load of cell 3 | reads at 3 of 3 (CVE-2019-11834) |
| D2 | `/*` | stuck at step 696, the load of cell 3 | reads at 4 of 3 (CVE-2019-11835) |
| D3 | `{"a" : 1}` | done at step 3,521, the C's cells | `{"a":1}`, a NUL, `}`, a NUL |
| D4 | `/*/` | done at step 986, the C's cells | a NUL, `*/`, a NUL |

  At D2 the two cells differ, and that is known: the hardened term probes a pointer that is more than one past the end where it is made, one cell before the C reads.
- `attempts/RefuteCjsonRed.lean`: six claims that must be refused.

## Predictions
| id | prediction |
|---|---|
| CJ1 (0A) | bf-1370, `Brownfield.CjsonJProbe`: `saltbuild EXIT=0`, 0 errors. `wf_cj`, `fn_cj`, `ok2_cj` and the control `wf_cj_short` each on propext at most. |
| CJ2 (R) | bf-1371, `Brownfield.RefuteCjson`: `saltbuild EXIT=0`, 0 errors, 11 `#print axioms` lines, each on propext, Classical.choice and Quot.sound at most. |
| CJ3 | In it, Lean's S1 run is stuck at (cap 0, cell 3) from D1 and from D2, within 4,000 steps: T's cell in both. So `refuted_D1` and `refuted_D2` hold for every postcondition. |
| CJ4 | In it, the runs from D3 (within 8,000 steps) and D4 (4,000) finish, and the cells they leave are `CJM.buffer` of the string: the SPEC and the term agree in Lean at two strings. |
| CJ5 (it can fail) | bf-1372, `attempts/RefuteCjsonRed.lean`: `saltbuild EXIT=1` with exactly 6 errors, each "`decide` proved that the proposition … is false", at 15:13, 19:13, 23:2, 28:13, 31:38 and 35:2 (derived from the file by a script). |
| CJ6 | The two generated files come out byte-equal again; 5 builds for the row in all, against the price's 6 to 8. |

## What would show it wrong
Lean's stuck cell not T's, or a control that does not finish or leaves other cells: a finding about T, its interpreter or the SPEC, to be written down and not routed around. More than 4,000 steps in Lean at
D1 or D2 would make a large false `decide`, which can end the build without a message.
