# RESULTS — streams for the branches of DEFLATE that no stream took

The predictions are `PREDICTIONS-S4-DEFLATE-COVER.md`, pinned at cabad291 before any stream of the second population existed, with an addendum at 92271981
before its last ten existed. This page scores them. No proof and no existing table changes.

**In one line:** the 313 streams of the DEFLATE test could not tell the program from 14 wrong ones, and never went where 47 more are wrong; with 177 new streams, each
aimed, every `if` of the source goes both ways but two that no input turns, and every wrong program that a stream can reach is seen but five that give the right
answers.

On the 177 new streams the program agrees with zlib 1.4 and with the Lean specification on every one, under Rosetta 2 and on an x86-64 processor. No error was found in the program.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| CS1 | the repaired reading agrees with zlib, 167 of 167 | **HOLDS** | 167 of 167, with the output limit applied to zlib's output |
| CS2 | both readings agree with the Lean source; reason codes match its words one to one | **HOLDS** | 334 of 334, and 354 of 354 with the addendum (run s4v-002); ten of the fourteen codes occur, each with one wording |
| CS3 | the author's verdicts and reasons are right, 334 of 334 | **HOLDS** | 334 of 334: 109 and 11 accepted |
| CS4 | 103 of 105 `if`s go both ways; FAULT, OVF and function numbers one way; the same 16 room checks | **HOLDS** | the same, but 10 + 20 checks are now reached that were not |
| CS5 | 304 wrong programs: 260 seen, 39 not reached, five not seen, by name | **HOLDS** | the same |
| CS6 | those five are right programs | **HOLDS** in part by check | 13544n and 14149n: functions 2 and 3 are the same 114 instructions; the other three by argument |
| CS7 | the second population sees 137 of 137 wrong constants | **FALSE** | 133: not the places of 16, 17, 18 and 15 in the order table |
| CS8 | nothing existing changes | **HOLDS** | by `git diff`: no file of the first population, the image or the proofs |
| CA1 | CS1 to CS3 for 177 streams, 354 runs; 118 and 20 accepted | **HOLDS** | 177 of 177, 354 of 354; 118 and 20 |
| CA2 | the second population sees 137 of 137 | **HOLDS** | 137 of 137; the first, 112 |
| CA3 | the 167 rows and the numbers of CS4 and CS5 stay | **HOLDS** | the same |

**Why CS7 was false.** The population had no stream with a repeat code or a 15-bit code. The list of what no stream reads was made from the first population, which has
both, so the page did not miss them. Ten streams were added.

## The 1,840 conditional jumps (`S4-DEFLATE-JUMPS.tsv`; the driver loop has one more)
| how many | which | which way | how it is known |
|---|---|---|---|
| 103 | an `if` of the source | both; 95 on the first population | the marks, on the processor |
| 2 | an `if` of the source: 8159, 9436 | one | argued on the pinned page, not proved |
| 19 | the end of the loop that keeps a call's result | both | the marks |
| 28 | a function's number compared with 0, 1, 2 and 3, at seven places | one, or not reached | each place calls one function in every run |
| 1,195 | to the FAULT and OVF exits | never taken | `S4D.deflate_at`: before the answer no input takes one |
| 16 | to the RES exit | both, with less room | the marks, 20 small streams at 56 rooms; and the interpreter names the same 16 |
| 477 | to the RES exit | never taken | a check before it in the run asked for at least as much room; measured on the 20 streams, not proved |

## The wrong programs and the wrong tables
- **The first population alone** sees 243 of the 304 wrong programs, goes past 14 without seeing them, and never reaches 47. **The second alone** sees 255, and
  both see 260.
- **The 14** (`S4-DEFLATE-MUTANTS-1.tsv`). Nine are seen now. One stops after the first stored block, whatever follows. Three treat an incomplete code set wrongly. One counts the
  1-bit codes where only longer ones should count. Four skip the loop that keeps a call's result, so a variable holds what was there before.
- **The five that stay** are right. Two call function 2 for function 3. 5571n, 5613n and 6444n change a test that matters only for a set with no codes. The only set that can
  be empty is the distance set of a dynamic block, and there the changed test gives the same answer.
- **The 137 constants** (`S4-DEFLATE-CELLS.tsv`). The first population does not see 25, all of them bases and extra bits of length codes 263, 276 and 278 and of distance codes 1 to 8, 10
  and 14. So the limit on `RESULTS-S4-DEFLATE.md`, that some entries were never read, is removed.

## Run it again
`K7=… SALTBUILD=… ZINFLATE=… s4/s4-deflate-cover.sh NAME WORK`: the listing, the Lean source's answers, and every step, each table compared with the committed one.
Run s4v-003 is the one scored. `reds_deflate_cover.py WORK` then plants six errors in copies, among them a wrong byte of the Lean source's output, a zlib that accepts
one rejected stream, and a stub that marks the wrong way; each is named by the step that should name it. Without Lean: `cover_deflate.py WORK second jumps first both cells`, which is what the job `s4-hardware.yml` runs on an x86-64 processor.

## Limits
- **Both ways at each jump is not every path**, and the wrong programs differ from the right one at one jump, the wrong tables in one constant, by one.
- **A wrong program counts as seen when a verdict, a size, a reason or the output differs, or when it does not end within 2 seconds.** The right program takes milliseconds.
- **8159, 9436, the 28, the 477 and three of the five rest on arguments or on a few runs.** The theorem does not need them: it covers every input.
- **The room checks** are measured on 20 small streams. A stream that goes deeper than all of these would show there only as the RES exit, which the theorem allows.
  *(2026-12-19, later: no stream can. A theorem bounds the room for every input, and excludes RES: `RESULTS-S4-DEFLATE-ROOM.md`.)*
- The marks come from an image with a stub at each jump. It gives the plain image's results on all 980 runs, and it is not the proved program.
- **Two machines**: Rosetta 2, and an Intel Xeon 6975P-C (the job `s4-hardware.yml`, run 50484101611 at 1d23bf34), where the five tables are byte-equal to
  the local ones. The interpreter and the Lean source ran on the Mac only.
- Read by a non-author at c062b1f3 (#170); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
