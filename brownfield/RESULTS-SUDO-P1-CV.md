# RESULTS — STATUS-vir row 705, stage 0b: p1's value port onto its `--cap-var` term (PREDICTIONS-SUDO-P1-CV, pinned 27ce716)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. the pin, with the wrapper, the reds tool and cv_port's `exclude` key (27ce716);
2. the generated GreenUnescD6P1CvV.lean and the two reds, unedited, committed before any build (c96fb58);
3. Addendum 1 (PV5's first site re-derived), committed at 12:07:34, before bf-402 ran (2dc6751);
4. bf-401 green, then the reds bf-402 and bf-403.

**`Brownfield.UP.unesc_packed_p1_cv_value` is GREEN at the first build** (bf-401: `saltbuild EXIT=0`, 0 errors in both orders,
no `sorry`; GreenUnescD6P1CvV built in 6.2 s).
- It is row 704's `unesc_packed_p1_value`, word for word, with `eUnescPackedP1 ua size fr k` read as
  `eUp' ua size fr k := ((eUp size k).subst 0 (.const (.cap fr))).subst 0 (.const (.cap ua))`. That is T's `--cap-var` term for
  sudo 1.9.5p1's VULNERABLE loop, closed by from's cap at Γ₀ index 0 and user_args's at index 1.
- It is on `[propext, Classical.choice, Quot.sound]`, as are d3V and d1V; `eUp'_eq` is on `[propext]`.
- The default block (`upRet`, 3 memory ops and 3 inserted letE) was walked by d12V with the source's text: the same tactic text.

## Scored
| id | measured | verdict |
|---|---|---|
| PV1 | `up_chain`, the length `example` (12) and `up_default` (against `upRet`, the cap-var term's own default) close by `rfl` in bf-401. | **HOLDS** |
| PV2 | `eUp'_eq` holds by `rfl` on **[propext]**. | **HOLDS** |
| PV3 | GREEN, as above, with the SAME tactic text: every carried item is the source's after the 14 renames. **0 library lines, 0 new stepper rules, 0 edits** to the source, the TL files or the steppers. The pinned check `git diff --name-only --diff-filter=MDR 17bc9e7..HEAD` lists THREE files, not one: tools/cv_port.py (the declared `exclude` key) and **RESULTS-SUDO-D6-CV.md and RESULTS-ADLER-CV.md**, each changed by an appended addendum (Addendum 1's census of a false sentence). No Lean file is among them. | **HOLDS for every Lean, library and stepper file; the check as worded MISSED by two record files** |
| PV4 | **1 build to green** (≤ 2), `ticket P2`, on committed sources. **0 hand edits**: the file has one commit (c96fb58) and `--check` reads 1 of 1 identical after the build. Port-to-source time 6.2 s / 6.2 s (bf-350) = 1.0× (≤ 6×). | **HOLDS** |
| PV5 | bf-402 (attempts/UnescP1CvMutA.lean, line 273) gave `saltbuild EXIT=1` with **TWO errors, both on `eUp'_eq`**: **:276:0** "Not a definitional equality" and :279:431 "Type mismatch". 0 errors in unesc_packed_p1_cv_value. | **As pinned: MISSED by one line (:275:0 pinned, :276:0 measured). Addendum 1's re-derived site (:276:0, committed before the run): HOLDS. Count and the rfl site: HOLD** |
| PV6 | bf-403 (lines 273 and 279) gave `saltbuild EXIT=1` with **ONE error, at :292:64**, "Application type mismatch": the second `rfl` of `exact jUp (d0V …) rfl rfl` (jP's `ha'`). eUp'_eq is green; the block lemmas have 0 errors. | **HOLDS** |

## Warnings (linter, recorded, not silenced)
- One: :74:23, "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice", in d12V's `convert h2 using 1 <;> (…)`. That is the source's
  text, carried unchanged (the same tactic text is PV3's claim).

## Reading
- **The fourth cap-var port, and the first of a VULNERABLE program.** The port reused D6's machinery with two keys: `default` (m2's,
  for a default that holds memory ops) and `exclude` (new: dependents of the term that must not be carried, closed upward).
- **PV5's miss is a copy of a false sentence, and it was found before the run.** D6's DC5 and adler's AV6 said the declaration-level
  error sits on the `set_option … in` line. Every measurement (bf-273, bf-277, bf-287, now bf-402) puts it on the docstring's line.
  Both copies of the sentence are annotated (2dc6751).
- Queue: bf-401 waited about 34 minutes for the lock behind a P1 round; the reds then ran in 15 s and 5 s on its oleans.

**Next:** stage 1 (RESULTS-SUDO-P1-TYPED, bf-404, already green) and stage 2 (bf-405, now unblocked).
