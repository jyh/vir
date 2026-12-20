# RESULTS — a running time for the compiled DEFLATE

The predictions are `PREDICTIONS-S4-DEFLATE-TIME.md`, pinned at 884a631a before any Lean of this row was written; its addendum is pinned at b7a771e4, before
the second bound. This page scores them. Nothing proved is edited.

**In one line:** in the x86 model, at the test's addresses and under the premises of `deflate_room`, the specification's answer is in memory within
8,847,360 + 1,035 · (4,096 · (8 n + OUTMAX) + 2) machine steps, for n bytes of input and an output limit of OUTMAX bytes. So the time is proved to grow no faster than the sizes
do. The constant is not close to what real runs take.

## What is proved
The premises are `deflate_room`'s: every byte string and every OUTMAX below 2^32, both readings, any instruction lengths from 1 to 15 bytes, ENV room from 328 bytes to 65,520 and
STACK room from 192 to 65,528, any machine in the start state. A step is one instruction of the model.

| theorem | what it says |
|---|---|
| `S4D.deflate_time` | some n ≤ 4,320 · (4,096 · (2,048 + 8 n₀ + OUTMAX) + 1), for n₀ bytes of input, at which the machine is at H, not stopped, with the specification's answer in memory |
| `S4D.deflate_time_phases` | the same with n ≤ 2,048 · 4,320 + 1,035 · (4,096 · (8 n₀ + OUTMAX) + 2) |
| `S4D.oneA_time` | a closed instance of the first, in the least room: for 4b 04 00, the one byte 61 within 37,795,926,240 steps |
| `K7.sim_step_t` | generic: from a state where the step is allowed (`StepOk`), one word step of code that is `timed` (no fixed-width form) is matched in at most `scost tbl.length c` machine steps, a function of the step's code and of the number of entries in the table of functions, or the machine is at the RES exit, after a number of steps that is not bounded there. For unchecked code, a step whose result is a fault is left out (`hnf`) |
| `K7.cheap_static`, `K7.cheap_run` | generic: the cost of code that makes no call into the table and has no fixed-width form, the larger arm at each test; and of a call that is run on a budget, for code of returns, `let`s, calls and tests alone (no memory operation, `case` or fixed-width form) |
| `K7.deflate_x86_turns` | at any layout that meets the premises: the k-th visit to the loop head comes within the sum of the prices of the first k turns |

**The price of a turn** of the program's loop is 4,320 steps in mode TABLE, which fills a table of 2,048 bits, and 1,035 in any other mode: the other 27 that
work, and DONE and REJECT, where the loop turns at its answer.

## Why the proof is small
- **The counts were there.** Of the 36 lemmas about `runP` in `Sim3`, `SimApp`, `SimLet`, `SimRet` and `Step3` of `s3/S3/`, up to the lemma of one step, 20 state their count. The
  other 16 build their machine run as an explicit sum and then say only "for some n", ten of them "for some n > 0".
  `k7/tools/mk_timesim.py` copies 15 of the 16 and keeps the sum: 2,416 lines, of which 167 differ from their source. The 16th, that lemma of one step, is written out as
  `sim_step_t`, over every code form but the fixed-width one.
- **The cost of a step is a function of its code** and of the number of entries in the table of functions. So the cost of code without a call is a static sum, with the larger arm at
  each test. Mode TABLE's one call touches no memory, and the kernel runs its 2,048 cases on a budget of 3,975 steps.
- **The number of turns was bounded already**, by the measure that proved that the program stops.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| TM1 | `deflate_time` in the pinned form, three standard axioms, no premise added | **HOLDS** | run s4d-009, `saltbuild EXIT=0`: the axioms of 40 theorems printed, none outside the three |
| TM2 | the script is enough for at least 12 of the 16 lemmas | **HOLDS** | 15; two of them need a higher limit on elaboration, and no line of proof by hand |
| TM3 | K is between 1,500 and 5,000, and TABLE needs it | **HOLDS** | 4,320 |
| TM4 | the kernel checks the 2,048 costs in eight parts, each in less than 8 GB | **HOLDS** | the whole process that has all eight had at most 6.5 GB resident |
| TM5 | at most 15 builds to the first green of the last theorem | **HOLDS** | 5, with 3 red ones beside them |
| TM6 | no turn takes more than K instructions on 490 streams, and the longest at least 70 % of K | **HOLDS, by the interpreter** | 4,149 of 4,320, 96 %, counted by `steps.c`. The pin says "on real x86-64": no count here is a processor's |
| TM7 | the first bound is at least 100 times the count | **HOLDS** | at least 5,783 times |
| TM8 | `deflate_time_phases` in the pinned form, at most 6 builds | **HOLDS** | 2, with a red one beside them |
| TM9 | the second bound is between 10 and 100 times the count for at least one run, and no count is above it | **HOLDS, not blind** | at least 27.9 times. When the addendum was pinned, `steps.c` had run and the bound is a formula, so this ratio could have been computed then |

TM6, TM7 and TM9 are tests, by `steps.py`. `steps.c` interprets the committed machine code, decoding its bytes itself, and counts instructions. On 980 runs, 490 streams in both
readings and 55,808,214,088 instructions, its verdict, length and reason are those that the processor gave, and so is the output of the runs in the second table,
which records it. No control here changes a byte of the machine code (the router's RX4 does, `RESULTS-S4-ROUTER-TIME.md`). The counts are in `S4-DEFLATE-STEPS.tsv`.

## How loose it is
- **The price of a turn is close:** real turns reach 96 % of it in mode TABLE and 97 % in the others.
- **The number of turns is not.** The measure gives each bit of input and each byte of output 4,096 turns. Most need a few. The second bound's turns,
  2,048 + 4,096 (8 n + OUTMAX) + 2, are at least 53.70 times the turns counted on each of the 980 runs (`o-copy-0`).
- **But some bits need many.** A stream of 800 empty blocks, 10 bits each, makes the program build its code tables 800 times: 1,000 bytes take 834,048 turns and
  418,097,540 instructions, 0.04 seconds under Rosetta 2. There the second bound's turns are 39.29 times the count, and its instructions 81.13 times (each rounded
  down). So on that input no bound 82 or more times smaller than the second holds. Over the 980 runs the second bound is at least 27.94 times the count
  of instructions (`o-copy-0`, 5 bytes): divided by 28, it fails there.
- OUTMAX is in the bound, not the length of the output. For the first 313 streams OUTMAX is 64 MiB, and the bound is mostly that.

**Run it again:** `K7=… SALTBUILD=… s4/s4-deflate-at.sh NAME WORK` for the theorems; `python3 s4/steps.py WORK` for the counts, one minute, after
`python3 deflate/corpus/gen_corpus.py --check deflate/corpus/data`, which writes the 250 mutated streams that are not committed; and `K7=… SALTBUILD=… python3 s4/reds_time.py WORK` for the
controls, 20 seconds. The output of `steps.py` is kept: `logs/steps-002.log` (`steps-001.log` is the run before it printed the ratios to two places). The 97 % of the
turns outside TABLE, the stream of empty blocks and the ratios above (rounded down to two places) are in that output and not in `S4-DEFLATE-STEPS.tsv`, whose column `in_mode` is the mode of each run's longest turn: TABLE in all 980.

## The controls
Each is one change to a copy, in `reds_time.py`. The unchanged copies do not fail: TX0a to TX0g, one for each of the seven parts (TX0g, the part of the calls,
was missing until a second read of #173). The output of a run is kept: `logs/reds-time-004.log`, with the line S4-KM of the file of copies (true: this tree's
compiler); it is the run of the script after a non-author read of #174, and past its header the same, byte for byte, as `reds-time-003.log`, the run before.
`logs/reds-time-005.log` is the run of the script after a round-2 read of #174 (an error's text ends only at a real message), the same past its header as
`reds-time-004.log`.
`reds-time-002.log` and `reds-time-001.log` are earlier runs, without TX0g and by the script before it read the axioms of the copies that must not fail and the
exit line. The runs that this page was first written from left no log.
`reds_time.py` also refuses an axiom outside the three on the last theorem of a copy that must not fail (TX5's negation among them); a `sorry`, in the backquotes
Lean prints (until the read of #174 it looked for single quotes, which Lean does not print, so it saw none); an exit line that is not the one expected; and an ID
that is not a control. Since that read it also refuses an error that is a limit of the elaborator or the kernel (a timeout of either, a recursion depth, memory,
simp's steps), wherever in the error's text it is, and an error outside every copy (before the first, in another file, or with no position). It does not read
what an error says otherwise. `s4/reds_checks.py` tries each refusal without Lean, with a stand-in for the build that prints each message as a committed log
holds it (the kernel's two texts, which no log holds, from the source of the toolchain): `logs/reds-checks-003.log`. There the script at 3a29c234 passes 17 of
the 20 changes made for this file (three wrong exit lines, a `sorry`, `sorryAx` on TX0a and on TX5's negation, eight limits, an error in another file and one
with no position, an unknown ID) and refuses three (no S4-KM line, a copy without its axiom line, an error before the first copy); the script at 9ce2ba77
misses twelve of them: it passes eleven (the `sorry`, the eight limits, the errors in another file and with no position) and refuses the error before the
first copy for another reason: it charges that error to an extra entry, `imports`, which its verdict counts and does not print (every copy prints as
recorded; a round-2 read of #174 found that this page gave the wrong reason). The script at 0da6424e misses three: a limit after a line of the error that
begins with a quote or with the word `info` or `warning`, which ended the error's text there (the same read). The run of 0da6424e is
`reds-checks-002.log`. `reds-checks-001.log` is the run before the read of #174, whose
stand-in printed the `sorry` in the quotes Lean does not use.

| id | the change | predicted | fails in |
|---|---|---|---|
| TX1 | K is 4,319 | `deflate_x86_time`, or the lemma that states K | `deflate_x86_time`, and nothing else |
| TX2 | a word copied at a return costs 5, not 6 | `loop_run_t` | there, and nothing else |
| TX3 | an `if` costs 1 less | `sim_ite_t` | there, and nothing else |
| TX4 | `tcost` takes the smaller arm of an `if` | `tcost_step` | there, and nothing else |
| TX5 | the calls have a budget of 3,974 | the part that holds the largest | `cost0`, the part for bit 0, is then false: the kernel accepts its negation |
| TX6 | a turn outside TABLE costs 1,034 | the lemma that prices a turn | `step_cheap_else`, and nothing else |
| TX7 | a unit of the measure pays 1,034 | the lemma that adds the turns up | `pays`, and nothing else |

## What went wrong on the way
- The red builds were limits on elaboration that the copies had lost, a cost that the elaborator unfolded too far, and three slips with names and unfolding. None was a fault in a statement.

## Limits
- **It is about the x86 model**, and a step is an instruction, not a time. How long an instruction takes on a processor is not a subject of this repository.
- **The answer is reached within the bound; the program does not stop there.** It is a fixed point of the loop, and the machine keeps turning. The theorem does not say at which step a
  reader may look: `deflate_room` says that the answer is there again at arbitrarily late visits to the loop head.
- **The fixed-width code form `mop` has no price here.** Neither program of this repository's tests uses it.
- `deflate_time_phases` is not proved to be the better bound by a theorem; it is smaller for all sizes by arithmetic.
- `steps.c` is an interpreter of this program's instruction forms only, and it is not proved. It is compared with the processor by the results of the runs, not instruction by instruction.
- Left no log, so they are the author's statements: TM4's 6.5 GB, the builds of TM5 and TM8 and their red ones, and the 0.04 seconds.
- Read by two non-authors at cb50c63e (#173): the statements and the build, and the logs and the numbers. The changes after that head are not read.
