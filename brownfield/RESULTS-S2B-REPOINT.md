# RESULTS — STATUS-vir row 580 part (a): stages 1–4 on the THIN chain (PREDICTIONS-S2B-REPOINT, pinned at 9cc8428)

Scored by the 129th vir head on local branch `brownfield-layer`.

**The pin's condition held:** bf-249 read `saltbuild EXIT=0` (RESULTS-S2B-X86). The pin is NOT void.

The edit was made by tools/mk_repoint_thin.py at 9cc8428 and committed at 3798f25, before its first build.

| id | verdict | receipt |
|---|---|---|
| R1 | **HOLDS** | The script's output: `TOTAL population=8 import-edits=4 token-rewrites=8`, then `after write: population modules still reaching the fat chain: 0`. `git diff --stat`: 5 files (EnvCv, InstCv, SrcR, SrcTransfer, StaticsCv), 10 insertions and 10 deletions. Undoing the edits (strip `VIRC.B.`; `…T` back to `…B` on the import lines) gives back HEAD's text for all 5 files (cmp). HEAD's EnvCv held 0 `VIRC.B.` tokens, so the undo strips only the edits. |
| R2 | **HOLDS** | bf-250 (attempts/RepointProbe.lean: InstCv and S3T.Proved in ONE file), `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders, 0 sorry. All 8 re-pointed modules were REBUILT in it (SrcTransfer 1.5 s, SrcR 3.9 s, StaticsCv 4.9 s, EnvCv 1.3 s, TransferCv 10 s, SrcCv 49 s, SrcTyped 1.2 s, InstCv 1.2 s). `maxHeartbeats` occurs 0 times in SrcR and SrcCv. No edit beyond the script's. |
| R3 | **HOLDS** | InstCv's `#check @Brownfield.S2BI.crc32_cv_compiled`: bf-244 lines 1217–1252 against bf-250 lines 2355–2390, whitespace-flattened. They are IDENTICAL after exactly one `VIRC.VRel` → `VIRC.B.VRel` (bf-244 holds 1 `VIRC.VRel`; bf-250 holds 1 `VIRC.B.VRel` and 0 `VIRC.VRel`). The unreplaced comparison differs, which is the control. Axioms `[propext, Classical.choice, Quot.sound]`. `CV B.VRel=true VRel=false`. |
| R4 | **HOLDS** | RCOUNT `modules=8 constants=297 leaks=0`. Every `RP` line reads `leak=0`. `PLANT rPlant leak=1`. |

## Reading
- **Row 580 (a) is DONE.** crc32_cv_compiled, stage 4's value theorem, and S3.B.compile_x86_proved, the x86 edge's B twin,
  now elaborate in ONE environment. The statement is unchanged except that its VRel is now the thin chain's.
- The fat chain (Sim2B … NoOvfSrcB) is no longer imported by any stage module. It stays in the tree as the record of rows 568–575.
- **Next is part (b):** compose crc32_z's compiled x86 run with crc32_cv_compiled's value. Every source-side premise of
  S3.B.compile_x86_proved is already a stage lemma: cv_typedB, cv_wfB, cv_fnOk, cv_ok2, cv_hlen, cv_good, cv_hT, envRel_cap2 and
  loader_ok. Two pieces are new:
  - `hP : NoFaultP` for crc32's instance;
  - excluding the conclusion's `ovf` disjunct, from stage 1's noovf run by the word machine's determinism.
  The x86-layout hypotheses (ilen, hb, hNm, hNt, hL, hcanon, hretc, hstub, DriverCall, hrip, hlive) stay parameters, as they are
  in compile_x86_proved itself. Its predictions are pinned first.
