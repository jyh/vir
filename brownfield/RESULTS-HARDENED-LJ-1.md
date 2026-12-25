# RESULTS — STATUS-vir row 746, strlcpy's stages 1 + 2 and 3, HARDENED (pinned 5d64e11)

Scored by the 178th vir head on local branch `brownfield-layer`. The order: the pin with its tool, the measurement file and bf-614's
log (5d64e11); the objects, bf-615's log, ADDENDUM 1 and both reds (9b423e9); bf-616 and bf-617 (the reds).

**The hardened strlcpy term is typed, statically checked, transfers its value to the typed instance, and is in range at every
configuration of its ⟶₂ run.** `svj_value_typed` is the plain `sv_value_typed` plus `hbyte`; `strlcpy_cvj_srcInRange` and
`svj_srcInRange_typed` are the plain claims renamed, with no new hypothesis. Stage 3 needed a stepper the tree did not have: StepJ's
`vrunRSNJ` splits src's movechk guard, and strlcpy's in-range proof is written for SrcRS's deciding steppers, so the new module
StepJS adds `vrunRSJ`/`vrunRSBJ` (the deciding steppers, then StepJ's two hardened alternatives). With them SrcSvj is SrcSv's
tactic text with the stepper names changed and one disclosed budget: `s3R` (block 3, one read in each arm of the guard) measured
236,109 heartbeats before the pin, elaboration and kernel together.

| id | measured | verdict |
|---|---|---|
| HL9 | The seven committed files `cmp`-equal to the budgeted dry run (scratch, before any build). | **HOLDS** |
| HL10 | bf-615: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, the first build of all seven; `svj_typedB` and the controls built as stated (`ctlSj_untyped`, `ctlSj_tint`, `ctlSj_nostore`, `ctlSj_ok2_big` false, `ownSj_untracked` true, `lift_tySj` by `rfl`); by tokens (scratch stmt_diff.py) `svj_value_typed` = the plain statement + the `hbyte` binder, `eTyS` → `eTySj`; `strlcpy_cvj_srcInRange` = the plain + `eSv'` → `eSvj'`; `svj_srcInRange_typed` = the plain + `eTyS` → `eTySj`; 18 axiom sets on [propext], 12 on the three. Only `s3R` carries a budget; `y12R` built at the default. | **HOLDS** |
| HL11 | SrcSvj built from the text whose self-check reads 50 changed lines: the provenance, the StepJS import, 23 stepper lines (`−`/`+`) and the two budget lines; no hand step, no added tactic line. | **HOLDS** |
| HL12 | bf-616 (audit, red A): `saltbuild EXIT=1`, **ONE error, at :43:93** (`Application type mismatch`), as ADDENDUM 1 placed it; `svj_value_typed` then reads `sorryAx`. | **HOLDS** |
| HL13 | bf-617 (audit, red B): `saltbuild EXIT=1`, **ONE error, at :179:30** (`Application type mismatch`), as placed; the claim then reads `sorryAx`. | **HOLDS** |
| HL14 | 4 logs (bf-614 the measurement, bf-615, bf-616, bf-617) against the bound 5. From the toplevel, `git diff --name-only --diff-filter=MDR 5d64e11^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 11). | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- The budget's need is measured with the kernel included (`#count_heartbeats` under `Elab.async false`); `maxHeartbeats` bounds
  elaboration only, so whether `s3R` needs it at all is not measured (no `--skip-kernel` run). It is disclosed at its measured
  need, as p1's `y9R` and D6's `y12R` were.
- `y12R` (195,054 by the same count) built at the default: the margin is under 3 % of the kernel-inclusive count.
- strlcpy's stage 4a (InstSvj, X86Svj) and its witness are not done. 6 logs so far (bf-612..617) against the row's 8–13.
