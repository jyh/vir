# PREDICTIONS-SUDO-OWN-FIT-WIDE: the corrections of a non-author read of rows 1129 and 1130: the closed call with 2^20 cells behind the buffer, its input tied to its machine, and a sixth mutant of the controls on the data (row 1134)

Pinned 2026-12-22 by the 351st vir head, before the first build of the new Lean file, before the first run of its red, and before the first run of the changed mutant tool. The loop is that of sudo 1.9.5p1 (CVE-2021-3156), public and repaired since January 2021; the name writer that of c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**NOTHING HERE WAS ELABORATED OR RUN BEFORE THE PIN.** `Brownfield/S2B/SudoOwnFitWide.lean` and `attempts/SudoOwnFitWideMut.lean` were drafted by this head; no line of either has been seen by Lean. The sixth mutant of `tools/data_controls_mutants.py` has not run. A first build that is red by a slip of proof text is no falsifier; a STATEMENT that has to change is one.

**The read** (row 1131, by another model than the author's, read only: CONCUR, 0 HIGH, 1 MEDIUM, 3 LOW, 5 NOTE; no false and no vacuous theorem). What this pin answers of it:
- **MEDIUM:** RESULTS-SUDO-OWN-FIT says "nothing behind the buffer" (its title, the table of three outcomes, one "Not" sentence) and two comments of `SudoOwnFit.lean` say as much, where `p1_own_fit_pair` states ONE cell behind the buffer (`p1u_ran` and `p1c_ran` called with M = 1). The mend chosen: state more (M = 2^20, the largest that the two theorems take), and say on the page what is stated.
- **LOW 2:** the input (`own_fit_input`) and the machine (`calledF`) meet in a shared literal only. The mend: one closed line.
- **LOW 3:** the subject of commit 39f00d25 says that the mutants show EACH new control reaching its clause; the tool shows six of the seven, and "on the bug, the answer one less" reaches its two clauses only together. The subject stays (the commit is cited in records; history is not rewritten); the mend is a sixth mutant with both clauses out.
LOW 1 and the five NOTEs are sentences on pages and one committed output; they are mended at the score and predict nothing.

**Asked before this pin, so a record and no prediction (WF1).**
- `tools/open_census.py` on the two new Lean files: 0 findings.
- The two comments of `SudoOwnFit.lean` were edited before this pin (no statement, no proof; 110 lines before and after); the file has to be built again, which the build of the new file does.
- The red's site was read from its file by a script: line 18; of the second `by decide` behind `(2 ^ 20 + 1)`, the `by` is at column 198 and `decide` at 201.
- The reader's own execution of the judgement with both answer clauses out: "on the bug, the answer one less" accepts 191 of 191. WF5's number for that kind is taken from it; the other kind's is the tool's own log of row 1130.

| id | prediction |
|---|---|
| WF2 | `Brownfield/S2B/SudoOwnFitWide.lean`, three theorems on the machine `cpuF`. `calledF_input : Called (packed [[92]] ++ [0, 0]) (packed [[92]]).length 0x500000 cpuF`. `p1_own_fit_wide`: without checks and with them the machine is back (not stopped, at 0x500000, the stack pointer above the return address), and every cell i of the buffer's region with 2 ≤ i < 2 + 2^20 (with checks: cell 2 + i for i < 2^20) reads what it read on `cpuF`. `p1_own_fit_wide_last`: so for cell 1048577, without checks. |
| WF3 | Green in at most three builds, its three own `#print axioms` lines on propext, Classical.choice and Quot.sound at most, no heartbeat limit named, no `sorry`, no new lemma: `p1u_ran` and `p1c_ran` as they are, at M = 2^20. The seven own axiom lines of `SudoOwnFit.lean` in the same log are those of bf-1518, at the same line numbers (104 to 110). |
| WF4 | The red, `attempts/SudoOwnFitWideMut.lean` (the half without checks with M = 2^20 + 1): `saltbuild EXIT=1`, ONE error, at line 18, where `decide` refuses `2 ^ 20 + 1 ≤ 2 ^ 20`; column 198 or 201 (which token the message is put at is the less sure part); no timeout. |
| WF5 | `python3 -I -B tools/data_controls_mutants.py WORK` exits 0 and ends `DATA-CONTROLS-MUTANTS-END ok`: its five old mutants as in `logs/controls1130-mutants-001.log`, line for line, and the sixth, "cares, both answer clauses taken out": the script exits 1, and exactly two kinds accept a run, each every run: "off the bug, the answer one more, both programs" 10560 of 10560 and "the same, the answer one less, the room" 191 of 191. |
| WF6 | No statement and no proof of a Lean file that was there is changed (two comments of `SudoOwnFit.lean` are); `s4/cares_own.py` and `s4/sudo_short.py` are not edited. |

**Price:** 1 to 3 Lean runs for the green, the red one more; a stop at 5. One run of the tool (six runs of the image tests inside it, a few seconds each). Under the hold on large writes: one Lean run at a time under the build lock, started only with 20 GiB or more free, stopped under 15.
**What would show it wrong:** `p1u_ran` or `p1c_ran` not giving the cells at M = 2^20 without a new lemma; a statement of WF2 that has to change; the red green; the sixth mutant accepting a kind that is not one of the two, or fewer runs than all; an axiom beyond the three.
**What it will not say:**
- That NOTHING is written behind the buffer. 2^20 cells behind it read as they read before; a cell further behind is not named, and a cell written with what it held reads as it was.
- Anything of the reads of the run. "No access leaves a buffer" is the word of the line-by-line model of row 1129's pin check; no theorem in this tree states the accesses of this run.
- Anything "for every input": it is still ONE closed call.
- That the red's sentence is false: it shows where `p1u_ran`'s range ends.
- That each of the five clauses that are "covered only together" has a mutant of its own: the sixth mutant takes out one pair of them.
