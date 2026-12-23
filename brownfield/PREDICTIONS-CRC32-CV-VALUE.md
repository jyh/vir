# STATUS-vir row 567: zlib crc32_z's VALUE over T's `--cap-var` term, closed — predictions pinned before any Lean for it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after row 565 (RESULTS-CRC32-CV b038fcc: safety over
`eCv'`, GREEN). **When this file is committed:** no Lean exists for this row. The value file (GreenCrc32CvV.lean) and the
refutation (RefuteCrc32Cv.lean) are written after this commit.

## The object
The closed instance `eCv' crc b len g` of row 565, its fold `eCv'_eq` and `FatCv` (GreenCrc32Cv.lean). The cap-var term's emitted
initializer `tl_crc32_cv_crc_table_init`. **Measured at this commit:** its list literal is byte-equal to row 557's
`tl_crc32_crc_table_init` once the def name is set aside (`cmp` on line 11 against line 10; 256 cells).

## Predictions
| id | prediction |
|---|---|
| CW1 | **The two emitted tables are one table.** `cv_init_eq : tl_crc32_cv_crc_table_init = tl_crc32_crc_table_init` holds by `rfl`. |
| CW2 | **Value, with no new rule.** `CVV.crc32_cv_value`, with row 557's `crc32_value` statement over `eCv'` (hlen, and hinit against `tl_crc32_cv_crc_table_init`), is GREEN on `[propext, Classical.choice, Quot.sound]`. GreenCrc32V's six block lemmas (v9, v8, v6, v4, v3, v0) are re-targeted at `FatCv` with the SAME tactic text after renames, with its stepper `vrunCV` reused. vstepV's first alternative, `letRet_rule`, takes each inserted letE. 0 library lines and 0 new rules. |
| CW3 | **Budget:** GreenCrc32CvV.lean ≤ 160 lines (GreenCrc32MCV is 148), and RefuteCrc32Cv.lean ≤ 100 (RefuteCrc32MC is 77). ≤ 4 builds to green for the two together, each `ticket P2` on committed sources. |
| CW4 | **The red, CM2-R's shape, pinned GREEN:** without hinit the claim is FALSE. RefuteCrc32Cv.lean follows RefuteCrc32MC's route over `eCv'`, at the witness `wst [0] 256` (buf one cell 0 at cap 0, and the table, 256 zeros, at cap 1). The pieces: `frag_cv` (`Fragment.ok (eCv' …) = true`); `zrunCv` (T's S1 run of `lowerT (eCv' 0 0 1 1)` finishes with **0xff000000** at fuel 300, by `decide`); `crc32_cv_value_refuted_zero_table`; and `ValueNoInitCv`'s negation. The family's options are carried to every `Fragment.ok`/`lowerT` rfl and to the run (maxRecDepth 200000, and maxHeartbeats 0 on the run, as RefuteCrc32MC has them). 0xff000000 is rows 556 and 561's measured zero-table result, and the cap-var term computes the same function (RESULTS-T-CAPVAR TC4). The file is `saltbuild EXIT=0`, with 0 errors in both orders. |
| CW5 | **The control:** under hinit, the green instance at the witness's caps returns the spec's value (RefuteCrc32MC's control shape). It is in the same file and green. |

**What would show this file wrong:** a new rule or a library line; any axiom beyond the three on the value; the zero-table run
returning the spec's value (hinit would then not be load-bearing); a row edited after the Lean is committed.
