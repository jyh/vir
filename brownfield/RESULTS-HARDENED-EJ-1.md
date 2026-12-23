# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stage 0d: V2 and the value claim over the HARDENED term (pinned 6387f7f)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (6387f7f); the object, committed
before its build (9b25fb1); bf-523 (green); ADDENDUM 1 and the red; bf-524 (the red).

**c-ares 1.11.0's writer computes its value over the hardened term under the plain domain and one premise more.**
`EJ.cares_p1_cvj_value` is IT1's claim (from name's first zero, the domain `labsLt (2 ^ 31)`, and room z + 2) plus `hbyte`; the 5
poison statements V2 steps itself (blocks 0, 1, 4, 5, 27) are stepped by `vrunVJ`; the new proof text is 6 one-line byte facts, the
fixed writer's V2 facts at the same blocks, placed at the 1.11.0 file's own anchors.

| id | measured | verdict |
|---|---|---|
| HV1 | Byte-equal to the dry run (`cmp` 0); bf-523, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `o4V` and `cares_p1_cvj_value` on [propext, Classical.choice, Quot.sound]; the claim's statement, flattened with the names normalised, is the plain one with exactly the `hbyte` binder added. | **HOLDS** |
| HV2 | `letIteT` appears 0 times in the file. | **HOLDS** |
| HV3 | bf-524 (audit, o4V's `hbp''` deleted): `saltbuild EXIT=1`, **ONE error, at :158:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HV4 | 2 logs (bf-523, bf-524) against the bound 3. `git diff --name-only --diff-filter=MDR 6387f7f^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 3 new files: the control). | **HOLDS** |

**4 of 4 HOLD.**

## Where the 1.11.0 writer stands (row 738)
Stages 0a–0d DONE in 4 logs (bf-521..524). Left: VT (357 lines, 22 `vrunV`: `cares_p1_cv_value_tight`), then stages 1–4a by the
fixed writer's tools under the `Ev` → `Ej` renames. PRICE-HARDENED-WRITERS ADDENDUM 1: the 1.11.0 writer 10–19 logs; 4 spent.
