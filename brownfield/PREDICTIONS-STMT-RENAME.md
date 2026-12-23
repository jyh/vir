# STATUS-vir row 591: `#stmt_rename`, row 536's textual statement check at the Expr level — pinned BEFORE either build

Written 2026-12-02 by the 138th vir head on local branch `brownfield-layer`.

**When this file is committed,** Brownfield/StmtRename.lean and the two audit files exist and have never been built.

## Why
Row 536 checked that the movechk port's four adler statements are the old ones, by tools/check_mc_statements.py. That tool compares
`#check` PRINTS from a build log, as text, after `Brownfield.MC.` → `Brownfield.` and `tl_adler_mc` → `tl_adler`.
- A print can hide a difference: elided implicits, coercions printed alike, a notation.
- Row 583's `#stmt_id` compares Exprs, but only for its own generic-vs-instance shape, with a value allowance.

This is the same discipline for a namespace port: an Expr comparison whose ONE allowance is a constant rename.

## The instrument (Brownfield/StmtRename.lean)
- `#stmt_rename A B SRC DST` renames every constant `SRC.x` in B's statement to `DST.x`. The rename must fire.
- The result must equal A's statement with no difference outside metadata (`StmtId.firstDiff`, `==`, alpha-equivalence). There is no
  unfolding and no `isDefEq`.
- `norename` compares B's statement without the rename.
- A pass is a logged INFO line; a failure is a logged ERROR naming the first differing path.

## Two builds (one logged P2 audit each)
- **attempts/StmtRenameChecks.lean:**
  - the four pairs (Brownfield.adler_safe, adler_value1, adler_value_short, adler_value against their Brownfield.MC twins), each up to
    `Brownfield.MC ↦ Brownfield`;
  - `plantSame`: adler_safe's statement typed again as a `def … : Prop`, from GreenAdlerMC.lean:276-277.
- **attempts/StmtRenameReds.lean:**
  - the four pairs under `norename` (lines 17–20);
  - `plantLt`, adler_safe's statement with ONE change (`len ≤ L` → `len < L`), up to the rename (line 21).

## Predictions
| id | prediction | falsified if |
|---|---|---|
| SR1 | **The checks build is EXIT=0, with five `STMT-RENAME … IDENTICAL` info lines and no error.** All four pairs pass with the namespace rename ALONE: `tl_adler_mc` never appears in a statement, so the textual tool's second rule has nothing to do here. | EXIT ≠ 0, or any pair FAILS |
| SR2 | **plantSame reads IDENTICAL:** the retyped statement elaborates to the original. The plant's failure (SR3) can then only be its one change. | plantSame FAILS |
| SR3 | **The reds build is EXIT=1 with exactly FIVE errors, at StmtRenameReds.lean lines 17, 18, 19, 20 and 21, and none elsewhere.** plantLt's first differing path begins `stmt` + six `.piBody` + `.piTy`: inside its 7th binder's type (`hL`), not in its conclusion. | a different count, a line without an error, an error elsewhere, or plantLt's path not beginning so |
| SR4 | **The two instruments agree on all four pairs.** The textual tool over row 536's log (bf-131) reads 4 pairs, 0 failures, rc 0 (re-run while writing this pin). SR1 must read 4/4 IDENTICAL. | any pair on which they differ |

**What would show this file wrong:** a row edited after either build's log is read, or an audit file changed between this commit and
its build.
