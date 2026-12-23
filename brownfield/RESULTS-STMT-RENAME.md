# RESULTS — STATUS-vir row 591: `#stmt_rename` (PREDICTIONS-STMT-RENAME, pinned d79015b)

Scored by the 138th vir head on local branch `brownfield-layer`. The pin, Brownfield/StmtRename.lean and both audit files were
committed before either build (d79015b). One registered chain ran two logged P2 audits:
- **bf-348** (attempts/StmtRenameChecks.lean): `saltbuild EXIT=0`, 0 errors in both orders;
- **bf-349** (attempts/StmtRenameReds.lean): `saltbuild EXIT=1`, 5 errors in both orders.

## Scored
| id | measured | verdict |
|---|---|---|
| SR1 | bf-348 EXIT=0 with five `STMT-RENAME … IDENTICAL` lines and no error. Each of the four pairs (adler_safe, adler_value1, adler_value_short, adler_value) is IDENTICAL up to `Brownfield.MC ↦ Brownfield` with 2 constants renamed. The namespace rule alone sufficed; `tl_adler_mc` appears in no statement. | **HOLDS** |
| SR2 | plantSame (adler_safe retyped) reads IDENTICAL (2 renamed). | **HOLDS** |
| SR3 | bf-349 EXIT=1 with exactly five errors, at StmtRenameReds.lean:17, 18, 19, 20 and 21, and none elsewhere. | **HOLDS** |
| SR4 | The textual tool over bf-131 and `#stmt_rename` agree on all four pairs: equal and IDENTICAL. | **HOLDS** |

**The five error sites in bf-349:**
- **The four `norename` controls** each fail at `Brownfield.eAdler ≠ Brownfield.MC.eAdler`, after the statement's binders: seven
  `.piBody` for adler_safe, six for adler_value1, eight for adler_value_short and adler_value.
- **plantLt** fails at `stmt` + six `.piBody` + `.piTy…`: `LE.le.{0} ≠ LT.lt.{0}`. That is inside its 7th binder's type, as SR3
  predicted.

## What it changes
**Row 536's statement identity for the movechk port now has an Expr-level receipt beside its textual one.**
- The textual tool compared prints, which can elide implicits and coercions. `#stmt_rename` compares the terms, with one named
  allowance (a constant rename).
- Its control shows the rename is not vacuous, and its plant shows a one-symbol change is seen and located.
- The tool is generic in SRC and DST, so a later namespace port can use it. Its limit: the rename is by namespace prefix only, and an
  exact-name map is not implemented.
- check_mc_statements.py is kept; its verdicts are unchanged.
