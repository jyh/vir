# RESULTS — STATUS-vir row 738, the fixed writer's stage 0c: V1 over the HARDENED term (pinned 06d8d3b)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (06d8d3b); the object, committed
before its build (a3978c6); bf-509 (green); ADDENDUM 1 and the red (15197f6); bf-510 (the red).

**The writer's first value file carries the hardened term with one premise more.** `FJ.c8V` (the count loop) and `FJ.c19V` (the
copy loop) on the value triple are the plain lemmas plus `hbyte`; the 9 poison statements in their blocks are stepped by `vrunVJ`;
the new proof text is 5 one-line byte facts.

| id | measured | verdict |
|---|---|---|
| HG1 | Byte-equal to the dry run (`cmp` 0); bf-509, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `c8V` and `c19V` on [propext, Classical.choice, Quot.sound]; each statement differs from the plain one (names normalised) by exactly the `hbyte` binder (`diff`). | **HOLDS** |
| HG2 | `letIteT` appears 0 times in the file. | **HOLDS** |
| HG3 | bf-510 (audit, c8V's `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :75:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HG4 | 2 logs (bf-509, bf-510) against the bound 3. `git diff --name-only --diff-filter=MDR 06d8d3b^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## Where the fixed writer stands (row 738)
Stage 0a/0b (safety, RESULTS-HARDENED-FJ-0) and 0c (V1) DONE in 4 logs (bf-507..510). Left for the fixed writer: V2 (282 lines,
19 `vrunV`, its calls of c8V/c19V pass `hbyte`) and VT (351 lines, 22 `vrunV`), then stages 1–4a by the count's tools (TransferFj
transfers VT's `cares_fixed_cv_value{,_tight}` with `hbyte`). Then the 1.11.0 writer. PRICE-HARDENED-WRITERS ADDENDUM 1: both
writers 23–41 logs; 4 spent.
