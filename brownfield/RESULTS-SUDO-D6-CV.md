# RESULTS — STATUS-vir row 586, stage 0b: D6's green port onto its `--cap-var` term (PREDICTIONS-SUDO-D6-CV, pinned 595f503)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. the pin, with the generalized generator (595f503);
2. the three generated files and the two mutants, unedited, committed before any build (96a5513);
3. bf-272 green, then the reds bf-273 and bf-274.

**`Brownfield.UV.unesc_packed_cv_safe` and `Brownfield.UV.unesc_packed_cv_value` are GREEN at the first build** (bf-272:
`saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; target `Brownfield.GreenUnescD6CvV2`, all three files built: 6.2 s,
2.7 s, 2.1 s).
- They are row 548's `unesc_packed_safe` and `unesc_packed_value`, word for word, with `eUnescPacked ua size fr k` read as
  `eUv' ua size fr k := ((eUv size k).subst 0 (.const (.cap fr))).subst 0 (.const (.cap ua))`. That is T's `--cap-var` term,
  closed by from's cap at Γ₀ index 0 and user_args's at index 1.
- Both are on `[propext, Classical.choice, Quot.sound]`, and so is every printed block lemma. `eUv'_eq` is on [propext].
- This is the first cap-var port of a program with a POINTER result: 8 stores, 15 loads and 23 inserted `letE (ret <projection>)`.

## Scored
| id | measured | verdict |
|---|---|---|
| DC1 | `uv_chain`, the length `example` (18) and `uv_default` (against SD's own `dRet`) close by `rfl` in bf-272. | **HOLDS** |
| DC2 | `eUv'_eq` holds by `rfl` on **[propext]**. | **HOLDS** |
| DC3 | GREEN, as above, with the SAME tactic text: every carried item is the source's after the 16 renames. **0 library lines, 0 new stepper rules, 0 edits** to the sources, the TL files or the steppers. Outside tools/ the stage only adds files; the one tools/ change is the generator's declared move (RESULTS-SUDO-D6-SRC UR6's census). vstepV's `letRet_rule` took each inserted letE. That is read from the green, since vstepV has no other letE rule and no goal was left open. | **HOLDS** |
| DC4 | **1 build to green** (≤ 2), `ticket P2`, on committed sources. **0 hand edits** to a generated file: the generator ran once in `x` mode, and `--force` was never used. `--check` read 3 of 3 identical after the write. Port-to-source time ratios: 6.2/3.0 = 2.1×, 2.7/7.5 = 0.36×, 2.1/5.4 = 0.39× (each ≤ 6×). | **HOLDS** |
| DC5 | MA (attempts/UnescD6CvMutA.lean, one line, :203) gave bf-273 `saltbuild EXIT=1` with **TWO errors, both on `eUv'_eq`**: :206:0 "Not a definitional equality" (the declaration's command opens at :206 with `set_option … in`) and :209:488 "Type mismatch" (the `rfl` term). There are 0 errors in unesc_packed_cv_safe, which elaborated against eUv'_eq's stated type. | **HOLDS** (row 585's two-error rule, applied at the pin) |
| DC6 | MB (two lines, :203 and :209) gave bf-274 `saltbuild EXIT=1` with **ONE error, at :222:71**: the second `rfl` of `exact jUv (d0 …) rfl rfl` (column 71 of the 74-character line). Its expected type is `Atom.eval (sD 0 … ua fr …) = some …`, which is jD's `ha'`. eUv'_eq is green. d0–d18 have 0 errors. | **HOLDS** |

## What happened
- **The generator, generalized and checked against itself.** Row 585's mk_strlcpy_cv.py became an engine (tools/cv_port.py) plus a
  config wrapper per program. strlcpy's wrapper `--check` reproduces the four committed GreenStrlcpyCv files byte for byte, and a
  mutant config reads DIFFERS. The engine gained two source shapes that D6 has and strlcpy did not: a wrapped `open` line, and `/-!`
  headers (dropped with the items they head).
- **Both reds landed as pinned.** Row 585's SC5 miss (one error pinned, two measured) became the rule this pin applied.

## ADDENDUM (2026-12-04, 168th head): a false parenthesis in DC5
DC5's "(the declaration's command opens at :206 with `set_option … in`)" is false: in attempts/UnescD6CvMutA.lean the
`set_option` line is :205, and :206 is the docstring's first line. The measured sites (:206:0 and :209:488) and the verdict stand.
The rule, read from bf-273 and bf-277: the declaration-level "Not a definitional equality" sits on the docstring's first line after
`set_option … in`. Found when PREDICTIONS-SUDO-P1-CV PV5 copied the wrong line from this sentence (its Addendum 1).
