# PREDICTIONS — STATUS-vir row 746, strlcpy's stages 1 + 2 and 3: typed, statics, env, the value on the typed instance, in range (HARDENED)

Pinned 2026-12-05 by the 178th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them (the one measurement below is an attempts/ copy of the DRY stage-3 file, built before this pin and committed with
it). After RESULTS-HARDENED-LJ-0 (8/8). Templates: m2's and p1's stages 1–3 (RESULTS-HARDENED-MJ-1, 5/5; -UPJ-1, 4/5). The reds'
sites are fixed in a dated addendum after the objects exist.

## Measured before the pin (scratch, and one log)
- **The stage-3 stepper is new.** The plain in-range proof SrcSv walks the term with SrcRS's DECIDING steppers (`vrunRS` 22 times,
  `vrunRSB` once), which decide src's movechk guard `o + 1 = 0` from context; StepJ's only hardened in-range stepper, `vrunRSNJ`,
  is built on `vstepRSN`, which SPLITS that guard (the sudo rows walked both arms of their two-arm blocks with it). So the tool
  writes a NEW module, S2B/StepJS.lean (macros only, no declaration): `vstepRSJ` = `vstepRS`, then StepJ's two alternatives exactly
  as `vstepRSNJ` adds them (`srcR_pj` for a poison statement, `srcR_ret` for its else arm's `ret`); `vstepRSBJ` the same over
  `vstepRSB`. SrcSvj uses them in place of `vrunRS`/`vrunRSB`, one for one.
- tools/mk_strlcpy_cvj_s123.py (committed with this pin) into scratch: token renames printed (24, 22, 14, 14, 23, 10 per file; the
  typed names with no family token renamed by their own forms: `eTyS` → `eTySj`, `lift_tyS` → `lift_tySj`, `ctlS_` → `ctlSj_`,
  `ownS_` → `ownSj_`, the m2 lesson; `Γs` → `Γsj` in dotted tokens too, `Γs.length` → `Γsj.length`, the p1 lesson); none renamed
  twice, the stale check by pattern (asserted). Its self-check (every renamed token mapped back): TypedSvj, StaticsSvj, EnvSvj,
  SrcTypedSvj 1 line each (the provenance), TransferSvj 5 (provenance, the `hbyte` binder, its pass), SrcSvj 50 (provenance, the
  StepJS import, 23 stepper lines each `−` and `+`, and the two budget lines below). tools/open_census.py over the seven dry files
  (the budgeted set): **0 findings**. The new tokens `StepJS`, `vrunRSJ`, `vrunRSBJ`, `vstepRSJ`, `vstepRSBJ`, `Γsj`, `SRCSJ`,
  `eTySj`, `lift_tySj`, `ctlSj_untyped`, `ownSj_untracked`, `svj_typedB`, `svj_value_typed`, `svj_compile_noovf`,
  `strlcpy_cvj_srcInRange`, `svjArg`, `SRSvj` each occur 0 times in the tree (`git grep -w -F`, .lean and .py, the generator
  excluded).
- **bf-614** (audit, attempts/SrcSvjHB.lean: the DRY SrcSvj with StepJS's macros inlined, `Elab.async false`, every theorem under
  `#count_heartbeats in set_option maxHeartbeats 3000000 in`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; every
  SRCSJ axiom set within the three. Per declaration (tools/hb_table.py; elaboration AND kernel, a seat card):
  **`s3R` 236,109** (block 3: one read in each arm of src's guard), **`y12R` 195,054** (block 12, the same shape), `y8R` 134,710,
  `s2R0` 56,448, `s0R` 50,983, `s2R` 22,686, `s5R` 14,186, `y15R` 12,008, the claim 3,263, `goRR`/`goR`/`jR` under 400. So the
  generator is run with `--budget 400000 --reading 236,109 s3R`: ONE disclosed `set_option maxHeartbeats 400000 in` before
  `s3R`'s docstring (the budget goes before the docstring: a seat card). `y12R` is left at the default, as m2's
  `y8R` (190,531) was: the named risk.

## The objects
`Brownfield/S2B/StepJS.lean` (NEW, macros), `TypedSvj`, `StaticsSvj`, `EnvSvj`, `TransferSvj` (stages 1 + 2), `SrcSvj`, `SrcTypedSvj`
(stage 3), by the tool with `--budget 400000 --reading 236,109 s3R`, from TypedSv … SrcTypedSv: token renames (`Sv` → `Svj`, `sv` →
`svj`, `SV` → `SVJ`, `Γs` → `Γsj`, `SRCS` → `SRCSJ`, the typed names above, the stage-0 modules and claims), `hbyte` on
`svj_value_typed` passed to `strlcpy_cvj_value`, `vrunRSJ`/`vrunRSBJ` for `vrunRS`/`vrunRSB` (22 + 1), the StepJS import, and the
disclosed budget on `s3R`.

## Predictions
| id | prediction |
|---|---|
| HL9 | The seven committed files byte-equal to the budgeted dry run. |
| HL10 | ONE build (the seven modules as targets) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `svj_typedB` and the controls as for the plain term (`ctlSj_untyped`, `ctlSj_tint`, `ctlSj_nostore`, `ctlSj_ok2_big` false; `ownSj_untracked` true; `lift_tySj` by `rfl`); `svj_value_typed` = the plain theorem's hypotheses plus `hbyte`; `strlcpy_cvj_srcInRange` and `svj_srcInRange_typed` the plain claims renamed; every axiom set within the three. No declaration but `s3R` carries a budget; `y12R` builds at the default. |
| HL11 | `vrunRSJ`/`vrunRSBJ` step every poison statement SrcSvj meets with no hand step and no new tactic line: SrcSvj's tactic text is SrcSv's plus the renames and the stepper names (the self-check above, kept by the build). |
| HL12 | **Red A** (attempts/TransferSvjMutB.lean, audit): `hbyte` dropped from `svj_value_typed`'s application of `strlcpy_cvj_value`: **ONE error** there; the site in the addendum. |
| HL13 | **Red B** (attempts/SrcSvjMutL.lean, audit): `hLs` weakened to `Ls ≤ 2 ^ 63` in `strlcpy_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLs` (`s0R`'s argument); the site in the addendum. |
| HL14 | Budget ≤ 5 logs at P2 (bf-614 the measurement, the green, two reds, one spare). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
the typed checker refusing the hardened term; a hypothesis beyond `hbyte`; a hand step or an added tactic line in SrcSvj; another
declaration over budget (`y12R` above all); an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the reds' sites (2026-12-05 16:39 PST, before the reds are built)
- **bf-615** (the seven modules as targets): `saltbuild EXIT=0`, 112 s by the log's stamps (most of it queued behind another seat's
  ticket), 0 errors in both orders, 0 `sorry`; all seven built (StepJS 1.1 s, TypedSvj 2.3 s, StaticsSvj 3.8 s, EnvSvj 1.0 s,
  TransferSvj 7.0 s, SrcSvj 29 s, SrcTypedSvj 0.9 s); 18 axiom sets on [propext] (TypedSvj's checks and controls, StaticsSvj's,
  the links) and `svj_compile_noovf`, `svj_value_typed`, the nine SRCSJ declarations and `svj_srcInRange_typed` on [propext,
  Classical.choice, Quot.sound]. GREEN at the first build. SrcSvj's two warnings (unused section variables in `y15R` :51 and
  `s5R` :112) are the plain SrcSv's own (:49, :110 in every log that builds it), two lines down.
- **Red A** attempts/TransferSvjMutB.lean: ` hbyte` dropped from line 43's application of `strlcpy_cvj_value` (`diff`: line 43
  only). **HL12's site: :43:93**, the first argument after the dropped one (`σ`), by the rule UJ-1's red measured (bf-583).
- **Red B** attempts/SrcSvjMutL.lean: line 175 (the claim's `hLs`, not the section variable) with `2 ^ 60` → `2 ^ 63` (`diff`:
  that line only). **HL13's site: :179:30**, the `hLs` argument of `s0R` in the claim's proof, by the rule UJ-2's red measured
  (bf-587). Both derived by codepoint column from the red files (scratch mk_reds1.py). No prediction moves.
