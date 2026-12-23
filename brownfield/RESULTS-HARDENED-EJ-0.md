# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stages 0a + 0b + 0c: the HARDENED term, its plumbing and V1 (pinned aa34bc5)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (aa34bc5); the objects, committed
before any build (5acf527); bf-521 (green); ADDENDUM 1 and the red (0362b8f); bf-522 (the red).

**The 1.11.0 writer's hardened term enters with its plumbing unchanged and its first value file one premise wider.** T's
`--poison-join --movechk-formed` print of c-ares 1.11.0's writer differs from the plain print in the dispatcher body only, and the
plain file's dispatcher plumbing (`ej_chain`, `ej_default`, the spliced entry `eEj'_eq`) re-targets it under renames alone. `EJ.c8V`
(the count loop) and `EJ.c19V` (the copy loop) on the value triple are the plain lemmas plus `hbyte`; the 9 poison statements in
their blocks are stepped by `vrunVJ`; the new proof text is 5 one-line byte facts, the fixed writer's V1 facts at the same blocks.

| id | measured | verdict |
|---|---|---|
| HE1 | The committed TL file is the scratch print (`cmp` 0); the three Lean objects are byte-equal to the dry run (`cmp` 0 each). The pin's measured census stands (one body line, 0 `FAULT`, 14 statements, 14 loads at −1). | **HOLDS** |
| HE2 | bf-521 (the first build): `wf_ej`, `fn_ej`, `ok2_ej`, `wf_ej_short` each on [propext]. | **HOLDS** |
| HE3 | bf-521: GreenCaresEncCvJ green; against the plain file with the renames reversed, only its header lines differ (`diff`); `eEj'_eq` on [propext]. | **HOLDS** |
| HE4 | bf-521: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `c8V` and `c19V` on [propext, Classical.choice, Quot.sound]; each statement, flattened, is the plain one with exactly the `hbyte` binder added (removing it gives the plain text, both lemmas); `letIteT` 0 times. | **HOLDS** |
| HE5 | bf-522 (audit, c8V's `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :75:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HE6 | 2 logs (bf-521, bf-522) against the bound 3. `git diff --name-only --diff-filter=MDR aa34bc5^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 6 new files: the control). | **HOLDS** |

**6 of 6 HOLD.**

## Where the 1.11.0 writer stands (row 738)
Stages 0a–0c DONE in 2 logs (bf-521, bf-522). Left: V2 (287 lines, 19 `vrunV`; its domain premise is `hlab : labsLt (2 ^ 31) …`
where the fixed writer's is `hz64`, so the anchors differ) and VT (357 lines, 22 `vrunV`), then stages 1–4a by the fixed writer's
tools under the `Ev` → `Ej` renames. PRICE-HARDENED-WRITERS ADDENDUM 1: the 1.11.0 writer 10–19 logs; 2 spent.
