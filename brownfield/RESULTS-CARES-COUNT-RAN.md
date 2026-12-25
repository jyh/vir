# RESULTS-CARES-COUNT-RAN: on its premises, the compiled count of c-ares 1.11.0, called at the data addresses where s4/ ran the name writer, comes back with the library's count in the answer cell and the name's cells as they were (row 1135)

Scored 2026-12-22 by the 352nd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-COUNT-RAN (fc8a269a: pinned before the first build of the new Lean file and before the first run of its reds). Two Lean runs, bf-1527 and bf-1528.
The count is the first pass of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**In one sentence** (`kv_ran`, `Brownfield/S2B/RanKv.lean`): for a name nm without a NUL and any bytes r behind its NUL, at most 2^20 cells together, with `cntL nm` below 2^31, any table of instruction lengths from 1 to 15, a canonical return address, and a machine at the call of the count (`CalledK`: twelve facts about registers and cells, the name in its cells), there is a number of steps after which the machine is not stopped, at the return address, with the status cell 0, the answer cell `cntL nm`, and every cell of the name holding what it held.

It is a theorem of the Lean model of the processor, for every name on its premises; no machine code was run for it. The statement names no store, no layout and no term but the program.

| id | prediction | outcome |
|---|---|---|
| KR2 | green in at most three builds; four own axiom lines on the three at most; no `sorry`, no heartbeat limit; the pinned statements | **HOLDS.** bf-1527, the FIRST build: `saltbuild EXIT=0`, `COUNTS err=0`; `Built Brownfield.S2B.RanKv (13s)`; lines 222 to 225: `callKv`, `kv_ran` and `kv_ran_closed` on `[propext, Classical.choice, Quot.sound]`, `calledK_of` on `[propext, Quot.sound]`. The words `sorry`, `timeout` and `heartbeat` occur 0 times in the log. The file is the pin's (`git diff --quiet fc8a269a HEAD -- Brownfield attempts tools` rc 0 at the score). |
| KR3 | `calledK_of` field by field from the writer's `Called`, `rfl` for `rip`; `callKv` gives a `DriverCall` of two words in s4/'s layout, with a store of the name's region alone | **HOLDS.** Both are in the green file as they were pinned. |
| KR4 | the closed call: before, a pattern in the status cell, 0 in the answer cell, 2 in the fourth argument cell; after, back at 0x500000, status 0, answer 2, the name's cells 92, 46, 0 | **HOLDS.** `kv_ran_closed` is in the green file with that statement. |
| KR5 | the reds: `EXIT=1`, two errors, at lines 56 and 71, each a type mismatch | **HOLDS.** bf-1528: `saltbuild EXIT=1`, `COUNTS err=2`. `attempts/RanKvReds.lean:56:14: error: Type mismatch`: `h.arg1` has `… = BitVec.ofNat 64 (l.length + 1)` where the second word of `[scaleLay fr, BitVec.ofNat 64 l.length]` is expected. `71:2: error: Type mismatch`: `kv_ran …` has the answer `BitVec.ofNat 64 (cntL nm)`. No timeout. (The first error is at column 14, the `exact`; the tool had printed column 20 for `h.arg1`. The columns were the less sure part.) |
| KR6 | no file that was there is edited | **HOLDS.** `git diff --stat cbc4acf5 fc8a269a` names four new files. |

**Price:** pinned 2 to 3 runs and one, a stop at 5; spent 1 and 1.

**What it means for the two passes.**
- Step (1) of way A is done in both halves: the count's run is said in raw cells at the same data addresses as the writer's.
- The reading of RESULTS-CARES-COUNT-OUT holds: the writer's machine at its call, with nothing changed but `rip`, is the count's machine at its call (`calledK_of`). The count takes its two arguments from the first two of the four argument cells and needs no layout of its own. (A note of my read of the price had feared that it would.)
- On ONE name the two numbers agree by the kernel: on the machine `cpuO` of `S2B/CaresOwn.lean`, whose fourth argument cell was WRITTEN with 2 by hand, the count started at its own code returns 2 in the answer cell. That is one closed name, not the sentence over two runs.
- What is left for that sentence: the caller's moves between the passes as a function of the machine alone (set `rip`, the four registers, the return address, the two bound cells and the argument cells; READ the size from the answer cell into the fourth argument cell), and the two runs joined. The count leaves the stack pointer one word above where the writer's call wants it, and nothing is said here of the bound cells or of the argument cells after the count's run: the caller's moves have to set them.

## What it does not say
- **Not the two passes on one machine.** See above.
- **Nothing of a cell that is not the name's, the status cell or the answer cell.** The count writes on the stack and in the environment; the theorem is silent on them, on the buffer, on the bound cells and on the argument cells after the run.
- **Not that the two codes do not overlap.** The model keeps code outside memory: a program is an argument of the run. `baseK` is 2 GiB above the base of the writer's code and 2 GiB under the data; the size of neither code is proved here (each is at most 2^40 bytes by the bound that the canonical-address premise uses, which is not enough).
- **Not that s4/ ran this program.** No byte of the count has run on a processor. "s4/'s addresses" are the data addresses of its runs of the writer.
- **The limit that binds is the 2^20 cells; the premise on 2^31 excludes nothing.** `kv_ran` has two premises on size: the name, its NUL and what stands behind it are at most 2^20 cells (`hl2`), and `cntL nm < 2^31` (`hK`). Under the first the second always holds: `cntL s = 1 + lc s + tl s` (GreenCaresRel.lean), `tl s` is 0 or 1, and `lc s ≤ s.length` (`lc_le`, GreenCaresWholeJS4c1.lean), so the count is at most 2^20 + 1. That is arithmetic on three lines of the tree; no theorem of this row states it. *(This line read "Nothing of a count of 2^31 or more" until a non-author read of 2026-12-22: a limit that binds nowhere, with the one that binds not named in this section. The pin's "a bound under 2^31" as a thing that would show it wrong could be met by no statement that has `hl2`.)*
- **"Compiled" is the project's own compiler in Lean, and "the library's count" is the Lean function `cntL`.** The program is `S3.lower3u` (the lowering WITHOUT bounds checks) of the term that the translator T made from the LLVM of a function cut out of the library's file (`object-CARES/cares_count.c`: the size computation, upstream lines 101 to 113); T is untrusted. No C compiler's output is the subject of the theorem. That `cntL` is what the library computes is the value theorem for that term and a test against a native run (`GreenCaresCountV.lean`, `tools/cares_count_check.py`); it is no theorem about the library. *(Added after the same read.)*
- **The reds show that these proofs do not give the mutants' sentences.** R1 reaches the clause that the row is about (the count's second word comes from the second argument cell). That R2's sentence is false is not proved.
- The closed call is on the smallest name on the bug, `\.`. The answer 2 is not 0, the status 0 replaces a pattern, and the name's first two cells are not 0; the third is 0, which an empty memory would read too.

## A debt of row 1136, said here
The non-author read of row 1133 noted that the docstring of `Called` in `S2B/RanUp.lean` says "as run_sudo.c has it" while c-ares files use it. That file is NOT edited (a change would build again everything that imports it). `CalledK`'s docstring in the new file says whose numbers they are: run_sudo.c's and run_cares.c's.

## The files
New: `Brownfield/S2B/RanKv.lean`, `attempts/RanKvReds.lean` (written by `tools/mk_ran_kv_reds.py`: `python3 -I tools/mk_ran_kv_reds.py . OUT`), the tool, PREDICTIONS- and RESULTS-CARES-COUNT-RAN, `logs/bf-1527.log`, `logs/bf-1528.log`.
