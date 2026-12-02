# STATUS-vir row 567: zlib crc32_z's VALUE over T's `--cap-var` term, closed — results against PREDICTIONS-CRC32-CV-VALUE (ac5fb57)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- the predictions ac5fb57;
- GreenCrc32CvV.lean (its block section written by tools/mk_crc32cv_value.py) and RefuteCrc32Cv.lean, committed before any build
  (49dd9c5);
- bf-203 GREEN at the first build.

**`Brownfield.CVV.crc32_cv_value` is GREEN** (bf-203: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, 15 s), on
`[propext, Classical.choice, Quot.sound]`. It is row 557's `crc32_value` statement over row 565's closed instance `eCv'`. With hlen,
and hinit against the cap-var term's own emitted initializer, zlib's original crc32_z over T's `--cap-var` term computes the bitwise
CRC-32 of buf[0, len) continuing from crc, and both regions are unchanged. **Without hinit the claim is FALSE**
(`CVR.cv_value_noinit_false`, same build), by T's own S1 run of the closed term's lowering at the zero table.

## Scored
| id | measured | verdict |
|---|---|---|
| CW1 | `cv_init_eq : tl_crc32_cv_crc_table_init = tl_crc32_crc_table_init` holds by `rfl` and **depends on no axioms** (bf-203). This was measured before the predictions: the list literals are byte-equal after the def name. | **HOLDS** |
| CW2 | GREEN on the three axioms (`CVV.u4` and `CVV.crc32_cv_value`). The diff ac5fb57..49dd9c5 **only adds files**, so **0 library lines and 0 new rules**. The block section is GreenCrc32V's under five renames, written by the generator, whose six renames each fired (11, 15, 9, 1, 7, 12). A second tool confirms it: BSD `sed` word-boundary renames of GreenCrc32V's section `diff` rc 0 against GreenCrc32CvV's (95 lines), and the control without renames differs on 32 lines. `vrunCV` was reused, and vstepV's `letRet_rule` took every inserted letE on the path. | **HOLDS** |
| CW3 | GreenCrc32CvV.lean is **139 lines** against ≤ 160 (95 generated). RefuteCrc32Cv.lean is **76** against ≤ 100. **1 build to green** for the two together (bf-203), against ≤ 4. It was `ticket P2` on committed sources. | **HOLDS** |
| CW4 | RefuteCrc32Cv, built in the same run, is GREEN on the three axioms. The pieces: `frag_cv` (rfl, at symbolic arguments); `zrunCv` (T's S1 run of `lowerT (eCv' 0 0 1 1)` on `wst [0] 256` finishes with **0xff000000** at fuel 300, by `decide`); `crc32_cv_value_refuted_zero_table`; and `cv_value_noinit_false`. The family's options were carried as pinned. zrunCv's axioms equal RefuteCrc32MC's zrunM's (bf-197). | **HOLDS** |
| CW5 | The control `example` (under hinit at cap 1, CW2's instance returns 0xd202ef8d) elaborates in bf-203 with no error. | **HOLDS** |

## Limits
- Fuel 300 was carried from the family. T's interpreter step count for this input was not measured. `decide` reaching `done`
  within the fuel is the measurement that the claim needs.
- Whether `frag_cv` and `zrunCv` need the carried maxRecDepth (and zrunCv maxHeartbeats 0) was not measured.
- The statements are about the CLOSED instance. The open term's Γ₀ typing (⊢₂, CENSUS-S2B route T-LET's typing step) is untouched,
  and caps still ride in the dispatcher's state tuple.
