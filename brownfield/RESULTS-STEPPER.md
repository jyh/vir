# STATUS-vir row 532: the block stepper and its control — scored as the builds land (PREDICTIONS-STEPPER ST1–ST7)

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. The predictions (7a0d881) precede every Lean file.
The library (4cf0284) and the green file with its red (fc37634) were each committed before their builds. The writer is also the
builder. **A non-author read is OWED.**

## bf-087: Stepper.lean, green on its first build
`saltbuild EXIT=0`, 4.5 s, 136 lines. `dispatch`, `dispatch_default`, `enter`, `enter_default` and `jump_congr` each print
[propext, Classical.choice, Quot.sound]. No program is named in the file. Data: 19,317,604 → 19,314,936 KiB (about 2.6 MB).

## bf-088: the red, ST6 FALSIFIED (5 errors, not 1), and what it found
`saltbuild EXIT=1`. The predicted error is present: GreenStepMut.lean:50:20, the tag-5 entry in `loop_st`'s succ case. vrun
stopped at block 4's src load, whose bound `0 + i < L` omega cannot prove when m ≤ L + 1. No error is logged at :49, the vrun
of block 4, so the failed `ldL` alternative was backtracked as designed. **But there are 4 more errors, and they are a defect of
the STEPPER, not of the mutant:**
- :40:32 and :68:4 are `omega could not prove the goal`, inside a vrun at a branch whose condition is FALSE in context: block 3
  in the zero case (i < m) and block 0 with ¬(16 < n). The counterexamples confirm this: each lists the hypotheses and nothing
  that refutes the negated condition. So `vstep`'s `ite_true_rule … (by simp … <;> omega)` alternative did NOT fail over to
  `ite_false_rule`. The nested `by` block's failure was logged and its proof replaced by `sorry`, so `refine` succeeded and
  `first` committed to the TRUE branch.
- :41:20 and :69:20 follow from that. The next `go` names the true tag (6, and 2), but the value carries the false branch's
  tag (4, and 1), so `hv`'s `rfl` fails.
- The same 4 errors would have hit the GREEN file (none of them involves hmL). **The red found it before any green build.**
- Why `ldL`'s `⟨by omega, by omega⟩` backtracked and `(by simp … <;> omega)` did not is NOT established here. The fix below does
  not depend on knowing why.

**The fix (Stepper.lean, before the next build):** every side condition moves out of a nested `by` and into the tactic
sequence after `refine` (`refine ite_true_rule rfl ?_ ?_; (simp … <;> omega)`, `refine ldL rfl ⟨?_, ?_⟩ ?_; omega; omega`).
A failure is then a tactic exception, which `first` backtracks. The last alternative becomes `fail`, so no real rule runs as
`first`'s final, error-recovering branch.

## Addendum 1: the red re-driven on the fixed stepper (bf-089), prediction pinned BEFORE the build
bf-089 is an audit build of the UNCHANGED attempts/GreenStepMut.lean, which rebuilds Stepper.lean first.
**Predicted (blind):** Stepper.lean builds with 0 errors. GreenStepMut.lean has exactly 1 error, at :50 (the tag-5 entry), and
none at :40, :41, :68 or :69. The score is written below this line after bf-089.
**Scored (bf-089 EXIT=1):** Stepper.lean rebuilt with 0 errors (4.2 s; the same five axiom lines). GreenStepMut.lean has exactly
1 error, at :50:20 (the tag-5 entry), and none at :40, :41, :68 or :69. **Add. 1 HOLDS:** the fixed vstep fails over at a false
branch. Data fell 19,309,356 → 18,052,688 KiB across bf-089's window, but the build's own new files total 1.5 MB
(`find .lake/build -newer`). An `com.apple.os.update-MSUPrepareUpdate` local snapshot is listed and softwareupdated is running,
so the writer is not this build.

## Addendum 2: bf-090, the green, 1 error, and what it says about the red
**bf-090 EXIT=1:** exactly 1 error, GreenStep.lean:49:20, the tag-5 entry. That is the same line as the red's. So vrun stops in
block 4 in the GREEN file too, and **the red's error at :50 did not discriminate its mechanism.** ST6's location match was not
evidence that the src load's bound stopped it. This is disclosed against my own red: the control did not reach its axis.
**Diagnosis, read from the code, NOT measured:** block 4's last in-block step is the nsw branch on `s + f (p + (0 + i))`. vstep
sends a branch's condition through the default `simp`, which rewrites `0 + i` to `i`. omega then meets the atom `f (p + i)`,
and the context bounds only `f (p + (0 + i))` (`hfi`). Green.lean:163 carries `hfi' := hf (p + i)` for this reason.
**The fix:** one line, `have hfi' := hf (p + i)`, in GreenStep's succ case (80 lines now). Stepper.lean's vstep doc says
so; its code is unchanged. The red is re-derived from the FIXED green by the same one-line sed, as attempts/GreenStepMut2.lean;
the old red stays as built.
**Predicted (blind), before bf-091 and bf-092:**
- bf-091 (`Brownfield.GreenStep`): 0 errors; `loop_st` and `green_st` on [propext, Classical.choice, Quot.sound]; the
  `type_of%` identity line holds.
- bf-092 (attempts/GreenStepMut2.lean): exactly 1 error, at :51 (its tag-5 entry). With bf-091 green, the two files differ in
  hmL alone, and the only step in block 4 that reads hmL is the src load's bound. So this red DOES discriminate.
- If both hold, the row is 6 builds (bf-087 … bf-092), ST7's bound exactly.
