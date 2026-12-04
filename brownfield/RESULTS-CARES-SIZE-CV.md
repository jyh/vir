# RESULTS — STATUS-vir row 722, stage 0b: c-ares' size value port onto its `--cap-var` term (PREDICTIONS-CARES-SIZE-CV, pinned 9baf9fd)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, with the wrapper, the reds tool and the two engine changes (splice_entry.py's optional parameter list, cv_port.py's
   mid-body `open`), each red first at 20ec508 (9baf9fd, 13:45:20);
2. the generated GreenCaresSizeCvV.lean and the two reds, unedited, committed before any build (2142369, 13:45:32);
3. bf-413 green, then the reds bf-414 and bf-415.

**`Brownfield.ZV.cares_size_cv_value` is GREEN at the first build** (bf-413: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`, 0 warnings in the port; GreenCaresSizeCvV built in 1.2 s).
- It is row 709's `cares_size_value`, word for word, with `eSize name` read as `eZv' name := (eZv).subst 0 (.const (.cap name))`.
  That is T's `--cap-var` term for c-ares 1.12.0's `cares_size_fixed` (`strlen(name) + 2`), closed by name's cap at Γ₀ index 0.
- It is on `[propext, Classical.choice, Quot.sound]`, as is z1; `eZv'_eq` is on `[propext]`.
- Block 1's inserted letE (after the toIntS step, before the load) was taken by z1's `vrunV` with the source's text.

## Scored
| id | measured | verdict |
|---|---|---|
| CV1 | `zv_chain`, the length `example` (3) and `zv_default` (against the source's `dRetZ`) close by `rfl` in bf-413. | **HOLDS** |
| CV2 | `eZv'_eq` holds by `rfl` on **[propext]**. | **HOLDS** |
| CV3 | GREEN, as above, with the SAME tactic text: every carried item is the source's after the 13 renames; SZ6's closed control (name = 0) elaborates. **0 library lines, 0 new stepper rules, 0 edits** to the source, the TL files or the steppers: `git diff --name-only --diff-filter=MDR 9baf9fd..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |
| CV4 | **1 build to green** (≤ 2), `ticket P2` on all three builds, on committed sources. **0 hand edits**: the file has one commit (2142369) and `--check` reads 1 of 1 identical after the builds. Port-to-source time 1.2 s / 1.2 s (bf-385) = 1.0× (≤ 6×). | **HOLDS** |
| CV5 | bf-414 (attempts/CaresSizeCvMutA.lean, line 101) gave `saltbuild EXIT=1` with **TWO errors, both on `eZv'_eq`**: **:104:0** "Not a definitional equality" (the docstring line) and **:107:150** "Type mismatch". 0 errors in cares_size_cv_value (it carries `sorryAx` from the failed equation, as a dependent must). | **HOLDS** (both sites, the count) |
| CV6 | bf-415 (lines 101 and 107) gave `saltbuild EXIT=1` with **ONE error, at :117:87**, "Application type mismatch": the last `rfl` of `exact jZv (z1 …) rfl rfl` (jZ's `ha'`). eZv'_eq is green; z3 and z1 have 0 errors. | **HOLDS** |

**6 of 6 HOLD.**

## Reading
- **The fifth cap-var port, and the first term with NO parameters.** The port needed two engine changes, not proof changes:
  splice_entry.py read only a parenthesised parameter list, and cv_port refused a top-level `open` after the body's leading opens.
  Each was refused at 20ec508 on this input (the red), and each leaves every earlier output byte-identical (the five old wrappers'
  `--check`, 16 of 16, before and after).
- **The docstring-line rule held at its first pinned use** (CV5's :104:0, derived from the rule rather than copied from a record;
  it is the rule bf-402 re-measured).
- The builds did not queue: all three ran back to back.
- Carried verbatim, as disclosed at the pin: the claim's docstring still says "over T's `--movechk` term".

**Next:** stage 1 (TYPED) for cares_size_fixed, on D6/p1's template (a store-free term), pinned first.
