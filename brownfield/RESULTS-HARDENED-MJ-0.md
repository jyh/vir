# RESULTS — STATUS-vir row 745, m2's stages 0a–0d: the HARDENED m2 mutant's term, its SAFETY and its VALUE (pinned c269229)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (c269229); the objects
(T's print, then tools/mk_unesc_m2_cvj.py), committed before any build; bf-601 (green); ADDENDUM 1 and the red; bf-602 (the red).

**The m2 mutant (sudo's fixed `unescape_one` with both room checks removed), translated with unwritten reads FAULTING, is safe and
has its value at L2 under the plain claims' hypotheses plus ONE premise, `hbyte`:** `MJ.unesc_m2_cvj_safe`, `unesc_m2_cvj_value`,
`unesc_m2_cvj_value_hzc`. 8 poison statements stepped by `vrunVJ` with no hand step; 8 one-line byte facts (4 per file that reads).

| id | measured | verdict |
|---|---|---|
| HM1 | TL_unesc_m2_mcvj byte-equal to the scratch print (`cmp` 0): 8 statements, 23 loads, 10 stores, 0 `FAULT`. | **HOLDS** |
| HM2 | bf-601: `wf_mj`, `fn_mj`, `ok2_mj`, `wf_mj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HM3 | bf-601 is the first build of the four files: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the three claims = the plain statements plus the `hbyte` binder (stmt_diff.py, each); every axiom set within the three; `letIteT` 0 times. | **HOLDS** |
| HM4 | bf-601 has no error anywhere. | **HOLDS** |
| HM5 | bf-602 (audit, w1's `hbo1` deleted): `saltbuild EXIT=1`, **ONE error, at :114:29**, as ADDENDUM 1 placed it. | **HOLDS** |
| HM6 | 2 logs (bf-601, bf-602) against the bound 4. `git diff --name-only --diff-filter=MDR c269229^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- m2's stages 1–4a (TypedMv … TransferMvV; SrcMv, whose block 8 has the two-arm shape: measure before the pin, as p1's; X86Mv,
  X86MvV) are not done. 23 logs so far for the row (bf-580..602).
