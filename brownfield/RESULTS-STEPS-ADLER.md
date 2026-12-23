# RESULTS: how soon the compiled adler32_z returns (STATUS-vir row 996)

The predictions are `PREDICTIONS-STEPS-ADLER.md`, pinned at 512a52d8 before any line of the two-word checker or of the instance was
written. This page scores them. No proof that existed before is edited.

**In one line:** in the Lean model of x86-64, zlib's `adler32_z`, compiled by the proved compiler with `adler` and `len` as constants of
the program, is back with `adlerVal` of its buffer (the Adler-32 continued from the given `adler`) after at most **242,729 + 620 · len**
instructions, for every length below 2^63 that the buffer holds. Steps are counted from the state at the program's first instruction
(`cpu.rip = base`) to its return. It asks for what `adler_x86_reaches` asks for, the same text, `hb0` (on the initial adler when len = 1)
included. Nothing is measured on adler32_z's machine code: the tightness below is of the word program, from the prices the printer printed.
*(Corrected after the non-author read, F2: the first version said "the Adler-32 of its buffer ... for every buffer and every length".)*

## What is proved
| theorem | what it says |
|---|---|
| `adler32_x86_steps` (S2B/X86AvSteps.lean) | what `adler_x86_reaches` says, and the number of steps is at most 242,729 + 620 · len. Its premises are those of `adler_x86_reaches`, the same text (whitespace aside, 1,435 characters each; `probes/steps2/premises_same.py`, whose control, crc32_z's theorem, differs) |
| `cheap_main2` (StepsCheck2.lean) | generic: if the two-word checker accepts a table of claims for a compiled dispatcher, `start2` succeeds (the main code reaches the dispatcher with no test, the first claim's two words constants) and the first claim's box holds those constants, then no run of the word program costs more than the main code's price and that claim |
| `av_labels` (S2B/X86AvSteps.lean) | the kernel evaluates the two-word checker on adler32_z's compiled dispatcher, with adler and len left as variables, and it accepts the 31 claims |
| `adler32_x86_steps_at` (S2B/ClosedAvSteps.lean) | a closed call that meets all the premises: ClosedAv.lean's call of `adler_x86_reaches_at` (two bytes), copied by `probes/steps2/mk_closed_steps.py`; `closed_call` decided hEnv and hStk. No premise; bf-1225 |
| `av_ax1` to `av_ax5`, `cv_na4` (S2B/X86AvStepsCtl.lean) | the controls: which labels the checker refuses under each change; and the two-word checker accepts crc32_z's table of ten one-word claims (that table only: no lemma lifts every one-word result) |

## How
StepsCheck.lean follows one word of the dispatcher's argument. adler32_z has a loop inside a loop: the NMAX loop (labels 16 to 20)
runs `do { DO16 } while (--n)` (labels 18 and 19) 347 times, and len does not change while it does. A claim in len cannot pay for an
inner trip, and a claim in n cannot say what the exit costs. So `StepsCheck2.lean` (1,045 lines) gives a claim two words and a box:
`a + rx · x + ry · y` with x and y each in an interval. Its new forms are those the printer showed it needs:
- n is a 32-bit word, and `--n` is compiled as a 32-bit add of 4,294,967,295. Where the box keeps n in [1, 347], that add is n - 1, and
  the 32-bit test of it against 0 is a test of n against 1. That is all the twin's 32-bit forms take: the add only on the word itself
  and only when the sum wraps exactly once on the box, the test only an equality. No 32-bit subtraction was built, though the pinned
  route named one; adler32_z needs none. The pinning script's model of these forms (`w32_offset` in adler_claims.py) is wider; it
  agrees with the twin on adler32_z, and the next program's script is narrowed to the twin's forms (STATUS-vir row 1009). *(F3.)*
- a callee's word may be a constant (label 17 sets n to 347);
- a claim whose rate on a word is 0 over the whole range takes any word there: the `while (len--)` loops (labels 10 and 26) hand on
  len - 1 = 2^64 - 1 when len is 0, which the one-word checker refuses under any table.
Both sides of a call are linear in x and y on the box, so the four corners decide (`nbox`, three uses of `nseg`, StepsCheck's `line_le`
without the offset).

The claims are those `probes/steps2/adler_claims.py` derived from the printed prices before the pin; `probes/steps2/mk_av_steps.py`
copied them into the Lean files, with the main code's price and the controls' predicted lists (read from adler_claims.out since the
read's F5; the files it writes now are byte-identical to the committed ones, and a planted price or list changes them). The rate 620 is ⌈3,438,016 / 5,552⌉: one NMAX trip costs 3,438,016 for 5,552 bytes (each of 256
sampled lengths gives exactly that). The loops below 5,552 bytes cost more per byte (649 a byte, 16 bytes a trip; 3,419 a byte when the whole
input is under 16 bytes, labels 9 to 11; 4,603 a byte for the tail of up to 15 after the 16-byte loop, labels 25 to 27), and the 242,644 of label 0 is what pays for them.

## The predictions, scored
| id | prediction | result |
|---|---|---|
| NA1 | the twin names no program, at most 1,300 lines, no file of a proof edited | HOLDS: 1,045 lines; no definition names a program; StepsCheck, StepsRun and StepsMop unchanged (`git diff 512a52d8` lists none of them) |
| NA2 | the kernel accepts the 31 claims as written, in less than 60 s and 8 GB | HOLDS for the claims (no `a` raised) and the time: the module with the evaluation built in 4.7 s (bf-1222). **8 GB: UNMEASURED** as a footprint. A run that loads the imports and evaluates it once took 4.9 s with a largest resident set of 2.19 GB (`/usr/bin/time -l` around bf-1224; its output is `probes/steps2/bf-1224.time.txt`, not the log); a resident set is not a footprint, and the footprint guard samples every 5 s, longer than the run. *(F1.)* |
| NA3 | 242,729 + 620 · len; the premises of `adler_x86_reaches`; three axioms at most | HOLDS: `adler32_x86_steps` depends on propext, Classical.choice, Quot.sound (bf-1222) |
| NA4 | the twin accepts crc32_z's claims lifted to two words | HOLDS for the first clause: `cv_na4` (bf-1222), the twin accepts crc32_z's table. The second, "the one-word result is a case of it", is **NOT PROVED**: one table, and no lemma from `labels` to `labels2`. *(F4.)* |
| NA5 | at the word level the bound is above the exact price, 0.936 of it at 5,552 bytes, 0.993 at 21,552 | HOLDS as derived by the pinning script (adler_claims.out). Its "exact price" is the worst case over the printed paths, the larger arm at each test on data (label 12 tests adler), so 0.936 and 0.993 are upper estimates of the worst case's ratio. No Lean or machine measurement adds to it. *(F8.)* |
| NA6 | at most 15 runs of Lean from bf-1220 to the first green of `adler32_x86_steps` | HOLDS: 3 (bf-1220 red, one `omega` in the 32-bit add's case; bf-1221 the twin green; bf-1222 the instance and the controls green at their first build) |

## The controls (named in the pin; each a label-by-label evaluation, `refused2` or StepsCheck's `chk` per label)
| id | the change | predicted | the kernel |
|---|---|---|---|
| AX1 | the inner rate 9,893 is 9,892 at labels 18 and 19 | label 19 | `[19]` |
| AX2 | the rate 620 is 619 at labels 0, 6, 8 and 15 to 20 | labels 16 and 17 | `[16, 17]` |
| AX3 | StepsCheck's one-word checker, word 7 dropped (a + 9,893 · 347 at 18 and 19) | labels 10, 19, 26 | `[10, 19, 26]` |
| AX4 | the twin without "a claim with no rate takes any word" | labels 10 and 26 | `[10, 26]` |
| AX5 | the twin without the 32-bit forms | label 19 | `[19]` |
Each theorem states the predicted list as an equation the kernel decides, so a different list would have been a red at that line.
Not controlled: the third new rule, that a callee's word may be a constant (label 17's n := 347); no flag turns it off. *(F7.)*

## Runs
bf-1215 to bf-1219: the printer (bf-1215 red, `catOf` not qualified). bf-1220: the twin, red at one `omega` (a `+ 0` that simp did not
remove; taken through the existing `hc0` instead). bf-1221: the twin green. bf-1222: the instance and the controls green.
bf-1223: the measurement file red (a name not qualified at top level); bf-1224: the measurement. bf-1225: the closed call, green (3.8 s). bf-1227: the twin again after its 32-bit comments were made exact (the read's F3), green; its file_sha256 is the committed file's.
A FINDING about an instrument, not about the proof: during bf-1225 `tools/footprint_guard_all.py` read no process: its first
`footprint -p` call, on the build's lean, did not return for 10 minutes (the lean had ended), and the guard has no timeout on it, so it
never reached the build's EXIT line. Stopped by pid. Queued as a repair with a red first.

## Not claimed
A step is one instruction of the Lean model, not a time. Nothing here is measured on adler32_z's machine code, and the bound says nothing
of zlib's library function as clang compiles it. The checker's refusals say nothing about a program. The theorem gives the returned
value and the number of steps; it says nothing of the memory. As for crc32_z: clang at -O0 and the translator T are trusted, one byte
takes one cell of 8 bytes, and `adler` and `len` are constants in the program. *(F2.)*

## What a non-author read found, at 5a4e1520
**It holds, with corrections** (eleven findings, four MEDIUM, none about what the theorems state). The reader checked the pin's order, the
build logs against the committed files by sha256, the axioms, the conclusion of the theorem, that the claims and both Lean files
regenerate byte-identical from the pinned log, that the flags turn off exactly the rule each control names, and the premises by its own
comparison. Corrected here: NA2's memory half was scored without a footprint (F1); the one-line claim dropped the limits crc32_z's page
states (F2); the twin's 32-bit comments said more than its arms take (F3, the comments corrected in the code); NA4's second clause had no
proof (F4); the control lists and the price were typed into the generator (F5, it reads them now); and six words (F6 to F11). The commit
message of b978d7e2 says NA1 to NA6 "all hold": NA2's memory half and NA4's second clause do not. Not checked by the reader: the theorems
under `adler_x86_reaches`, and the footprint-guard finding.

**Build it again:** `./logged-build.sh NAME Brownfield/S2B/X86AvStepsCtl.lean`, seconds when its imports are built;
`python3 -I -B probes/steps2/adler_claims.py logs/bf-1219.log` (5 s) and `probes/steps2/mk_av_steps.py`, `premises_same.py`.
