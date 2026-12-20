# RESULTS: how soon the compiled adler32_z returns (STATUS-vir row 996)

The predictions are `PREDICTIONS-STEPS-ADLER.md`, pinned at 512a52d8 before any line of the two-word checker or of the instance was
written. This page scores them. No proof that existed before is edited.

**In one line:** in the Lean model of x86-64, zlib's `adler32_z`, compiled by the proved compiler, is back with the Adler-32 of its
buffer after at most **242,729 + 620 · len** instructions, for every buffer and every length. It asks for what `adler_x86_reaches` asks
for, the same text. Nothing is measured on adler32_z's machine code: the tightness below is of the word program, from the prices the
printer printed.

## What is proved
| theorem | what it says |
|---|---|
| `adler32_x86_steps` (S2B/X86AvSteps.lean) | what `adler_x86_reaches` says, and the number of steps is at most 242,729 + 620 · len. Its premises are those of `adler_x86_reaches`, the same text (whitespace aside, 1,435 characters each, compared by a script) |
| `cheap_main2` (StepsCheck2.lean) | generic: if the two-word checker accepts a table of claims for a compiled dispatcher, no run of the word program costs more than the claims allow |
| `av_labels` (S2B/X86AvSteps.lean) | the kernel evaluates the two-word checker on adler32_z's compiled dispatcher, with adler and len left as variables, and it accepts the 31 claims |
| `adler32_x86_steps_at` (S2B/ClosedAvSteps.lean) | a closed call that meets all the premises: ClosedAv.lean's call of `adler_x86_reaches_at` (two bytes), copied by a script; `closed_call` decided hEnv and hStk. No premise; bf-1225 |
| `av_ax1` to `av_ax5`, `cv_na4` (S2B/X86AvStepsCtl.lean) | the controls: which labels the checker refuses under each change; and the two-word checker accepts crc32_z's ten one-word claims |

## How
StepsCheck.lean follows one word of the dispatcher's argument. adler32_z has a loop inside a loop: the NMAX loop (labels 16 to 20)
runs `do { DO16 } while (--n)` (labels 18 and 19) 347 times, and len does not change while it does. A claim in len cannot pay for an
inner trip, and a claim in n cannot say what the exit costs. So `StepsCheck2.lean` (1,045 lines) gives a claim two words and a box:
`a + rx · x + ry · y` with x and y each in an interval. Its new forms are those the printer showed it needs:
- n is a 32-bit word, and `--n` is compiled as a 32-bit add of 4,294,967,295. Where the box keeps n in [1, 347], that add is n - 1, and
  the 32-bit test of it against 0 is a test of n against 1;
- a callee's word may be a constant (label 17 sets n to 347);
- a claim whose rate on a word is 0 over the whole range takes any word there: the `while (len--)` loops (labels 10 and 26) hand on
  len - 1 = 2^64 - 1 when len is 0, which the one-word checker refuses under any table.
Both sides of a call are linear in x and y on the box, so the four corners decide (`nbox`, two uses of `nseg`, StepsCheck's `line_le`
without the offset).

The claims are those `probes/steps2/adler_claims.py` derived from the printed prices before the pin; `probes/steps2/mk_av_steps.py`
copied them into the Lean files. The rate 620 is ⌈3,438,016 / 5,552⌉: one NMAX trip costs 3,438,016 for 5,552 bytes (each of 256
sampled lengths gives exactly that). The loops below 5,552 bytes cost more per byte (649 a byte, 16 bytes a trip; 3,419 and 4,603 a byte
for the last 15), and the 242,644 of label 0 is what pays for them.

## The predictions, scored
| id | prediction | result |
|---|---|---|
| NA1 | the twin names no program, at most 1,300 lines, no file of a proof edited | HOLDS: 1,045 lines; no definition names a program; StepsCheck, StepsRun and StepsMop unchanged (`git diff 512a52d8` lists none of them) |
| NA2 | the kernel accepts the 31 claims as written, in less than 60 s and 8 GB | HOLDS for the claims (no `a` raised) and the time: the module with the evaluation built in 4.7 s (bf-1222), and a run that loads the imports and evaluates it once took 4.9 s with a largest resident set of 2.19 GB (bf-1224, `/usr/bin/time -l`). The physical footprint was not read: the run is shorter than the footprint guard's sample of 5 s |
| NA3 | 242,729 + 620 · len; the premises of `adler_x86_reaches`; three axioms at most | HOLDS: `adler32_x86_steps` depends on propext, Classical.choice, Quot.sound (bf-1222) |
| NA4 | the twin accepts crc32_z's claims lifted to two words | HOLDS: `cv_na4` (bf-1222) |
| NA5 | at the word level the bound is above the exact price, 0.936 of it at 5,552 bytes, 0.993 at 21,552 | HOLDS as derived, by the script that pinned it (adler_claims.out); no Lean or machine measurement adds to it |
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

## Runs
bf-1215 to bf-1219: the printer (bf-1215 red, `catOf` not qualified). bf-1220: the twin, red at one `omega` (a `+ 0` that simp did not
remove; taken through the existing `hc0` instead). bf-1221: the twin green. bf-1222: the instance and the controls green.
bf-1223: the measurement file red (a name not qualified at top level); bf-1224: the measurement. bf-1225: the closed call, green (3.8 s).
A FINDING about an instrument, not about the proof: during bf-1225 `tools/footprint_guard_all.py` read no process: its first
`footprint -p` call, on the build's lean, did not return for 10 minutes (the lean had ended), and the guard has no timeout on it, so it
never reached the build's EXIT line. Stopped by pid. Queued as a repair with a red first.

## Not claimed
A step is one instruction of the Lean model, not a time. Nothing here is measured on adler32_z's machine code, and the bound says nothing
of zlib's library function as clang compiles it. The checker's refusals say nothing about a program.
