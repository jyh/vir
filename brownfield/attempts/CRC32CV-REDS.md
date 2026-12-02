# Row 565, crc32_z safety over T's `--cap-var` term, closed (PREDICTIONS-CRC32-CV CC4): the red, pinned AFTER the green (bf-201) and BEFORE its run

Written by tools/mk_crc32cv_reds.py (it refuses unless the hlen statement, the namespace lines and the pinned line each occur once).
attempts/Crc32CvMutB.lean is Brownfield/GreenCrc32Cv.lean at the green (cf7187b) with crc32_cv_safe's hlen weakened to `≤ Lb + 1`
and the namespace renamed CVSB. `diff` shows exactly those lines (11, 123, 129, 131–133). It is built as one audit at P2.

| red | the line | expected, written before the run |
|---|---|---|
| B | :123, hlen weakened to `≤ Lb + 1` | **ONE error, at :127:63**: "omega could not prove the goal", at the `by omega` for v0's hL (`len ≤ Lb`). len = Lb + 1 is now allowed, and the last byte's load would read one past buf. The column comes from the rule `index(line, "omega") − 1`, which gives 146:62 on Crc32MCMutB.lean (bf-194's measured position). No other error; eCv'_eq and v0–v9 are unchanged. |

**What would show this wrong:** any other count, any other position, or an error inside a block lemma.

**Measured (added after the run; the row above is unedited):** bf-202 `saltbuild EXIT=1`, ONE error in both orders, at
**:127:63**, "omega could not prove the goal". `CVSB.v3` and `CVSB.eCv'_eq` print the green's axioms, and only `CVSB.crc32_cv_safe`
carries `sorryAx`. As pinned.
