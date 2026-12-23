# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stage 0e: VT over the HARDENED term (pinned 1a3ca4a)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (1a3ca4a); the object, committed
before its build; bf-525 (green); ADDENDUM 1 and the red; bf-526 (the red).

**The tight value of c-ares 1.11.0's writer holds over the hardened term with one premise more.** `EJ.cares_p1_cvj_value_tight`
is the plain tight claim (the domain `labsLt (2 ^ 31)` and |(enc s).1| ≤ Lq) plus `hbyte`; VT's 10 poison statements (blocks 0, 1,
4, 5, 19, 20, 22, 23, 25, 27) are stepped by `vrunVJ`; the new proof text is 9 one-line byte facts. With EJ-0 and EJ-1, the 1.11.0
writer's stage 0 is whole: every file the plain writer's stage 2 transfers has its hardened twin.

| id | measured | verdict |
|---|---|---|
| HY1 | Byte-equal to the dry run (`cmp` 0); bf-525, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `o4T` and `cares_p1_cvj_value_tight` on [propext, Classical.choice, Quot.sound]; the claim's statement, flattened with the names normalised, is the plain one with exactly the `hbyte` binder added. | **HOLDS** |
| HY2 | `letIteT` appears 0 times in the file. | **HOLDS** |
| HY3 | bf-526 (audit, c19T's `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :81:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HY4 | 2 logs (bf-525, bf-526) against the bound 3. `git diff --name-only --diff-filter=MDR 1a3ca4a^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 3 new files: the control). | **HOLDS** |

**4 of 4 HOLD.**

## Where the 1.11.0 writer stands (row 738)
Stage 0 (0a–0e) DONE in 6 logs (bf-521..526), every object green at its first build, every red at its placed site. Left: stages
1–4a (TypedEv..X86Ev) by the fixed writer's tools (mk_cares_fixed_cvj_s12/s3/s4.py) under the `Ev` → `Ej` renames, the claims
gaining `hbyte` only. PRICE-HARDENED-WRITERS ADDENDUM 1: the 1.11.0 writer 10–19 logs; 6 spent.
