# STATUS-vir row 532: the block stepper and its control — scored as the builds land (PREDICTIONS-STEPPER ST1–ST7)

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. The predictions (7a0d881) precede every Lean file.
The green file with its red (fc37634) was committed before its builds; the library (4cf0284) was committed 29 s AFTER bf-087 started, carrying its log [CORRECTED, Add. 3, READ-532 F3; custody holds]. The writer is also the
builder. **A non-author read is OWED.**

**The result (read the addenda in order; the scores table is at the end):** `green_st`, sum_copy's green triple with
Green.lean's statement word for word, is re-proved by a GENERIC block stepper (bf-091 EXIT=0, standard three axioms). It takes
80 lines with no raised limits, against Green.lean's 269 lines carrying 4,000,000 heartbeats [NOT LIKE-FOR-LIKE, Add. 3: proof lines 41 against 118, and the stepper costs 141 + 80 = 221 new lines against 122 for sum_copy alone]. No tag test is walked by hand.
ST1-ST5 HOLD (ST3 with a letter note), ST6 is FALSIFIED as written (its re-drives hold), and ST7 holds on the count, with its df
clause falsified in its letter by an OS writer. 6 builds.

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
**Scored (bf-091 EXIT=0; bf-092 EXIT=1):** bf-091: GreenStep built in 1.9 s with 0 errors. `loop_st` and `green_st` each print
[propext, Classical.choice, Quot.sound], and the `type_of%` identity line holds. bf-092: exactly 1 error, GreenStepMut2.lean:51:20,
the tag-5 entry. **Both parts of Add. 2 HOLD.** Since the two files differ in hmL alone, this red is the one that discriminates.

## The scores (after bf-092)
| id | measured | verdict |
|---|---|---|
| ST1 | `sc_chain` (T's sum_copy dispatcher = `chain 0` of `splitN 64`'s blocks and default) closes by `rfl` at the default limits, and the length line reads 7 (bf-091). | **HOLDS** |
| ST2 | Stepper.lean closed on its first build (bf-087) with no program named, every theorem on the standard three axioms. One BEHAVIOURAL defect in a tactic, `vstep`, was found by the red (bf-088) and fixed before any green build. No lemma changed. | **HOLDS** (the lemmas); vstep's fix is in Add. 1 |
| ST3 | green_st closes; the identity line holds. GreenStep.lean holds 0 `ite_true_rule`, 0 `ite_false_rule`, 0 `Dl`, and no simp set naming `t_sumcopy_body`. That name occurs on 3 lines: the chain fact, `go`'s block lookup, and the length `example` that ST1 itself prescribed. The prediction said "only in the chain fact and the enter wrapper", so the third line is a letter miss I name here; it is ST1's instrument, not a proof step. | **HOLDS**, with that letter note |
| ST4 | GreenStep.lean 80 lines (≤ 110; Green.lean 269). `loop_st` + `green_st` span 41 lines, :30-53 and :56-72 (≤ 60; Green.lean's `loop` + `green` 127). Stepper.lean 141 lines (≤ 220). Every block entry is one `refine go <tag> …` line: 9 of them, plus 3 `exact jump` lines that close the jumps INTO the loop invariant (Green.lean: 10 `app_fix_rule` lines, each followed by a dispatcher unfold and its tag walk). | **HOLDS** |
| ST5 | GreenStep.lean has 0 `set_option`, at the default limits. Green.lean's `loop` and `green` carry maxHeartbeats 4,000,000 and maxRecDepth 20,000. The file built in 1.9 s; Green.lean's builds read 3.5-5.4 s in bf-005, bf-007, bf-026 and bf-063 [CORRECTED, Add. 3: bf-087 to bf-092 only REPLAY Green]. | **HOLDS** |
| ST6 | bf-088 had 5 errors, not 1. The predicted :50 was present, but the green (bf-090) stops on the same line, so it did not discriminate. Re-driven: Add. 1 (bf-089) and Add. 2 (bf-092) each HOLD, and bf-092 discriminates. | **FALSIFIED** as written; its re-drives HOLD |
| ST7 | 6 builds, bf-087 … bf-092 (≤ 6). Data, by df before and after each build: under 3 MB for each, EXCEPT bf-089's window at −1.26 GB. That build's own new files total 1.5 MB, and an OS-update snapshot was being staged. | **HOLDS** on the count; the df clause is **FALSIFIED in its letter** at bf-089, not by the build |

## What it settles
- **Entering a block costs one line, not a walk of the tag tests before it.** `dispatch` is proved once for every T dispatcher
  (both shapes: the fault default and `--no-default`). Each program pays one `rfl` (its chain fact) and one closedness lemma.
- **A block's straight line costs one `vrun`,** whose side conditions are omega over the context. The program writes what
  omega needs (its invariant's facts, in simp's normal form), the jumps, and the loop inductions. GreenStep has 41 lines of
  proof proper against Green.lean's 127, at the default limits [CORRECTED, Add. 3: 118 like-for-like, theorem keyword to last proof line].
- **The red earned its keep:** it caught a defect in the stepper (a nested `by` that fails is logged, not backtracked) before
  any green build. Then the green showed that the red had not reached its axis, and the second red does.

## Row 530 re-priced from this (an estimate, not a measurement)
sum_copy by the stepper is 80 lines for 7 blocks and 1 loop. adler32_z is 31 blocks, 5 loops, 35 loads and 175 layer ops, all
value-free for safety (PRICE-ADLER-TRIPLE). At about one `go` line per block entry plus 15-25 lines per loop, its triple prices at
**200-350 lines.** Before it, vstep needs **30-60 lines of new rules**, each one alternative and each red-tested:
- TLGreen's `mopR` for a layer op;
- a one-region load (adler32_z has `buf` and no second region);
- the moving pointer slot (C1);
- `enter_default` for its `--no-default` chain, already proved.

That stays inside PRICE-ADLER-TRIPLE option B's 200-400. The open risk is named, not priced: a `chk` layer op (a checked add)
whose `MOp.apply` can return `none` would make safety depend on a value. Row 530's predictions must count the `chk` ops in T's
term first.

## Addendum 3 (the same head): evidence's READ-532 taken (CONCUR)
The read is the seat brief of read 532, re-driven by its script. Every finding is taken, and each
wrong sentence above is corrected in place with an [Add. 3] marker.
- **(1) YES:** `dispatch` + `enter` cover every dispatcher llvm2s1.py:745-749 can emit, in both modes. A change there, or at
  :258 or :409, re-opens it. A mismatch fails the chain fact's `rfl` and never gives a false green. The length `example` is the
  one line that checks splitN's fuel read the whole chain. It is kept for adler32_z (GreenAdler.lean, length 30).
- **F1 MED (80 vs 269 is not like-for-like):** like-for-like, from the theorem keyword to the last proof line, it is **41 against
  118** (122 with the four set_option lines), not 127. For sum_copy ALONE the stepper costs 141 + 80 = 221 new lines against 122.
  So **the stepper pays from the next program, or from a bigger one**, not from sum_copy. ST4's verdict stands on its stated
  bounds. The headline and the "settles" bullet are corrected. Row 530's 200-350 INCLUDES adler32_z's own definitions (state
  builder, entry lemmas, Post); GreenAdler.lean is where that is measured.
- **F2 MED (a red cannot say where vrun stopped):** bf-089 :50, bf-090 :49 and bf-092 :51 print the same text. bf-092's
  attribution is inferred from the pair (bf-091 green, only hmL differs), not measured. **Taken for every later red:** a
  `show` of the expected goal shape right after the vrun under test, so the error names the stop. Row 530's reds
  (StepperAdlerRed.lean) are single `vstep` calls, and their errors are vstep's own named failure, or the named unsolved arm.
- **(3):** no red is the instrument for "only true side conditions"; the kernel check of bf-091 is. bf-092 shows only that vstep
  stops at an unprovable ldL bound. ldR's and stR's bound failures were never driven. Row 530's reds drive ld1's.
- **F3 LOW:** 4cf0284 carries bf-087's log, 29 s after the build started. Custody holds; the sentence is corrected.
- **F4 LOW:** Green.lean's 3.5-5.4 s are from bf-005, bf-007, bf-026 and bf-063. Corrected.
- **N1:** the reds took 3 builds against ST7's allocation of 1. The total of 6 holds.
- **R1:** Stepper.lean imports Brownfield.Green, and since row 530 also Brownfield.TLGreen. "Generic" is true of its TEXT, not
  of its import closure.
