# PREDICTIONS — STATUS-vir row 745, m2's stages 0a–0d: the HARDENED m2 mutant's term, its SAFETY triple and its VALUE

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After D6, p1 and the version theorem hardened (RESULTS-HARDENED-UJ-0..3, -UPJ-0..2, -VUJ-1). m2 is
`unescape_one` with both room checks deleted (row 600's mutant); its plain L2 files: GreenUnescM2Cv (safety under `hzc`, a zero
whose index + 1 fits user_args), V1 (the loop's value) and V2 (`unesc_m2_cv_value`, `unesc_m2_cv_value_hzc`). Template: D6's stage 0
(PREDICTIONS-HARDENED-UJ-0, 8/8). The red's site is fixed in a dated addendum after the objects exist.

## Measured before the pin (scratch; not predictions)
- m2's hardened print (UJ-0's measured section): 8 poison statements (blocks 1–6, two in block 8, one in each arm of its `o + 1 = 0`
  test), 23 loads (15 plain), 10 stores (10 plain), 0 `FAULT`.
- tools/mk_unesc_m2_cvj.py (committed with this pin) renames by TOKEN: `(?<![a-z])mv(?![a-z])` → `mj`, `Mv(?![a-z])` → `Mj`,
  `MV(?![A-Za-z0-9])` → `MJ` (so the prose ids MV1, MV2, MV9 stay), tokens ending `.py`/`.lean` (file names in prose) stay; its dry
  run renamed 12, 20, 11 and 16 tokens, none twice; every edit anchor at its count. `hbyte` as a token (not `hbytes`): 12 in the
  safety file (4 binders, 3 facts, 4 arguments, the header), 8 in V1, 7 in V2. tools/open_census.py over the four dry files: 0
  findings. `Brownfield.MJ`, `FatMj`, `TMj`, `TVmj`, `mj_chain`, `unesc_m2_cvj_safe`, `unesc_m2_cvj_value`, the modules and
  `tl_unesc_m2_mcvj` occur 0 times in the tree.

## The objects
- **0a** `Brownfield/TL_unesc_m2_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-SUDO/unescape_one_m2.O0.ll --layer
  --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_unesc_m2_mcvj`;
  `Brownfield/UnescM2CvjProbe.lean` by the tool.
- **0b** `Brownfield/GreenUnescM2CvJ.lean`: `vrunVJ` (12), StepJ imported, `hbyte` on w8, w1, w0 and `unesc_m2_cvj_safe`, 4 facts: w1
  `fr + o` (block 1), `fr + (o + 0)` (block 2, beside it), `fr + (o + 1)` (blocks 3–6); w8 `fr + o` (block 8, both arms).
- **0c** `GreenUnescM2CvJV1.lean`: `vrunVJ` (8), `hbyte` on w8V and w1V, 4 facts at the same addresses.
- **0d** `GreenUnescM2CvJV2.lean`: `vrunVJ` (4), `hbyte` on w0V, `unesc_m2_cvj_value` and `unesc_m2_cvj_value_hzc`; no fact.

## Predictions
| id | prediction |
|---|---|
| HM1 | The committed TL file is the scratch print byte for byte (so: 8 statements, 23 loads, 10 stores, 0 `FAULT`). |
| HM2 | UnescM2CvjProbe GREEN at its first build: `wf_mj`, `fn_mj`, `ok2_mj`, and the control `wf_mj_short` (false), within the three axioms. |
| HM3 | ONE build (target GreenUnescM2CvJV2, which imports the others) is the first build of all four files and is GREEN: 0 errors in both orders, 0 `sorry`; `unesc_m2_cvj_safe`, `unesc_m2_cvj_value` and `unesc_m2_cvj_value_hzc` each = the plain claim's statement plus the `hbyte` binder (the name aside); every printed axiom set within the three; `vrunVJ` steps all 8 statements (no hand step). |
| HM4 | At that build, no error at a read whose offset is a variable form already in context; any error is at block 2's `o + 0` form or a heartbeat limit (w1 and w1V step six statements each; w8/w8V's block holds a statement in each arm). |
| HM5 | **The red** (attempts/GreenUnescM2CvJMutB.lean, audit): the green safety file with w1's fact `hbo1` deleted: **exactly ONE error, in w1, at block 3** (the first read of from[o + 1]); the site in the addendum. |
| HM6 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it; a hand step; an axiom beyond the three; this file edited after the
objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:59 PST, before the red is built)
- **bf-601** (target GreenUnescM2CvJV2): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; UnescM2CvjProbe 1.1 s,
  GreenUnescM2CvJ 2.9 s, V1 2.9 s, V2 1.4 s; the probe's four checks and `eMj'_eq` on [propext]; `w1`, `unesc_m2_cvj_safe`, `w8V`,
  `w1V`, `w9V`, `unesc_m2_cvj_value`, `unesc_m2_cvj_value_hzc` on [propext, Classical.choice, Quot.sound]. Each claim's statement
  against its plain twin (scratch stmt_diff.py): the name and one inserted `hbyte` binder. GREEN at the first build.
- **The red** attempts/GreenUnescM2CvJMutB.lean: the green safety file with w1's `have hbo1 …` deleted by `awk` (`diff`: line 108 of
  the green only). **HM5's site: :114:29**, the second `rfl` of the `ite_cases` after `refine goMj 3 …; vrunVJ`, by the rule UJ-0's
  red measured (bf-581), derived by codepoint column from the red file. No prediction moves.
