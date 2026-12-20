# RESULTS — a running time for the compiled router

The predictions are `PREDICTIONS-S4-ROUTER-TIME.md`, pinned at dda4bff0 before any Lean of this row was written and before either cost was evaluated. This page
scores them. Nothing proved is edited; the new section, *A running time*, is in `s4/RouterAt.lean` after the closed instances and before the `#eval`s and the axiom
prints that end the file.

**In one line:** in the x86 model, at the test's addresses and under the premises of `router_at`, a call of the compiled checked router is back within 684 instructions,
whatever the message and the tables are (`router_back`). Where the source run returns a value or faults, its status is the one that `router_at` gives, and when it is DONE the 87 cells are the source run's
(`router_time`). The longest run that the test has takes 661.

This is a running time in the plain sense. The router is one call that returns, unlike the compiled DEFLATE (`RESULTS-S4-DEFLATE-TIME.md`), which is a loop that turns for ever.

## What is proved
The premises are those of `router_at` and `want_done_u` (`RESULTS-S4-ROUTER-AT.md`); none is added. A step is one instruction of the model. They are counted from the first
instruction of the program to its return, without the caller's call.

| theorem | what it says |
|---|---|
| `S4At.router_time` | the checked router, every world where the source run returns a value or faults: what `router_at` says, DONE, FAULT and OVF alike, after at most 684 steps |
| `S4At.router_back` | the checked router, every world, with no condition on the source run: back within 684 steps, with DONE, FAULT or OVF. The premises are `router_time`'s, which `emit_time` discharges on one world. Added after the predictions were scored: the proof is a non-author reader's of #173 (run s4km-013) |
| `S4At.router_time_u` | the unchecked router, where the test's oracle says DONE, with sender and topic in [0, 4): DONE with the oracle's 87 cells after at most 684 steps |
| `S4At.emit_time` | a closed instance: the emit world, every instruction 15 bytes long, returns DONE within 684 steps, with 0 at 0x200200000008 and 4 at 0x200200000298 |
| `S4At.run_time` | both programs: whatever state the compiler's word program reaches, the machine matches it after at most 684 steps; for the unchecked program, where no state that the word program reaches is a fault (`hnf`) |
| `S4At.cost_main` | the router's code makes no call into the table of functions and has no fixed-width form, and its static cost `tcost` is 681. That no run of it costs more is `K7.cheap_static`; the entry stub's 3 steps are added in `run_time` |

**The proof is short** because the parts name no program. `K7.cheap_static` bounds any run of code without a call and without the fixed-width form by a function of the code, and the kernel evaluates that
function for the router. `router_at` lost the number of steps in one place, a local lemma, and `router_time` is its own text with that lemma replaced.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| RT1 | all three proved in the pinned form, three standard axioms, no premise added | **HOLDS** | run s4rt-001, `saltbuild EXIT=0`: the axioms of 18 theorems printed, none outside the three |
| RT2 | NC is between 300 and 731 | **HOLDS** | 684, and the program has 731 instructions |
| RT3 | NU is smaller than NC | **FALSE** | the proved price of a step does not know whether the program has checks, so both numbers are 684 |
| RT4 | at most 6 runs of Lean to the first green of the last theorem | **HOLDS** | 3: one red, for a missing import, one that printed the cost, and the first green |
| RT5 | no run takes more than its number | **HOLDS** | 1,165 and 941 worlds; and 192 more, the second population, that the prediction did not name. The 941 are the unchecked runs with sender and topic in [0, 4): 936 end DONE, where `router_time_u` applies, and 5 end OVF (at most 125), where nothing is proved of the unchecked router |
| RT6 | the longest checked run takes at least 85 % of NC, and ends DONE | **HOLDS** | 661 of 684, 96.6 %, a world that is delivered |
| RT7 | the interpreter leaves what the processor left, on every world | **HOLDS** | 2,298 of 2,298: verdict, registers, room used and every changed cell |

RT5 to RT7 are tests, by `steps_router.py`: the interpreter of `steps.c`, which decodes the committed machine code itself, on `run_router.c`'s memory image. The counts are in
`S4-ROUTER-STEPS.tsv`.

| | longest DONE | longest FAULT | longest OVF |
|---|---|---|---|
| checked | 661 | 519 | 486 |
| unchecked | 589 | not run | 125 |

**For the unchecked program the number is loose**, 589 of 684. The two longest runs differ by 72 instructions. The dearest path has 18 loads and stores, so that is what 4
instructions of check for each would give. A price that knew about the checks would close most of the gap. It is not proved.

## The controls
Each is one change to a scratch copy. RX1 to RX3 are in `reds_at.py`, beside the controls of `router_at`, and RX4 is in `steps_router.py`. The unchanged copy does not fail.

| id | the change | predicted | fails in |
|---|---|---|---|
| RX1 | the cost is 680, and the number 683 | the lemma that states the cost of the checked program | `cost_main`, and nothing else; since #173 also `router_back`, whose proof states that cost (I wrote it in `reds_at.py` before its first run with it; the change and the log are in one commit, so nothing committed dates it) |
| RX2 | the unchecked number is 683 | the lemma that states the cost of the unchecked program | `router_time_u`, and nothing else: there is one cost lemma for both programs, so the lemma that was predicted does not exist |
| RX3 | the three steps of the entry stub are left out | `router_time` | `run_time`, and nothing else: that is where the steps are added |
| RX4 | one byte of the committed machine code is changed | the comparison with the processor's record | there, on 1,165 of 1,165 worlds |

So each control fails where its change is, and RX1 also where a proof states the number it changes (`router_back`). For two of them, RX2 and RX3, the
prediction named the wrong theorem.

The controls' output is kept: `logs/reds-at-004.log`, AM0 to AM5 and RX1 to RX3, with the first error of each declaration that fails and the line S4-KM of the
file of copies, which says over which compiler they were made (true: this tree's own, in `km/`) and that Lean got to the end of the file. AM0, the unchanged copy,
is green there; the file itself, with its axioms, is run s4km-013. It is the run of the script after a non-author read of #174; past its header it is the same,
byte for byte, as `reds-at-003.log`, the run of the script before. `logs/reds-at-005.log` is the run of the script after a round-2 read of #174 (an
error's text ends only at a real message), the same past its header as `reds-at-004.log`. `reds-at-002.log` and `reds-at-001.log` are earlier runs, by the script before it read the exit
line; `reds-at-002.log` has the line S4-KM, and the compiler of `reds-at-001.log` only its header names, the author's statement. The runs of RX1 to RX3 that this
page was first written from left no log.
`reds_at.py` now refuses (a second read of #173, and the read of #174) an exit line other than the one expected; a `sorry`, in the backquotes Lean prints (until
the read of #174 it looked for single quotes, which Lean does not print, so it saw none); an error that is a limit of the elaborator or the kernel (a timeout of
either, a recursion depth, memory, simp's steps), wherever in the error's text it is (until that read: only the first line, and neither the kernel's timeout and
memory nor simp's steps); an error outside every copy: before the first, in another file, or with no position (until that read: only the first); and an ID that
is not a control. It does not read what an error says otherwise: a wrong error at a recorded declaration passes.
`s4/reds_checks.py` tries each refusal without Lean, with a stand-in for the build that prints each message as a committed log holds it (the kernel's two texts,
which no log holds, from the source of the toolchain): `logs/reds-checks-003.log`. There the script at 3a29c234 passes 14 of the 17 changes it is given for
this file (three wrong exit lines, a `sorry`, eight limits, an error in another file and one with no position) and refuses three (no S4-KM line; an error before
the first copy and an unknown ID, both by a crash); the script at 9ce2ba77 passes ten of them (the `sorry`, seven of the limits, the two errors outside its
file), and the one at 0da6424e three: a limit after a line of the error that begins with a quote or with the word `info` or `warning`, which
ended the error's text there (a round-2 read of #174). The run of 0da6424e is `reds-checks-002.log`. `reds-checks-001.log` is the run before the read of #174, whose stand-in printed the `sorry` in the quotes Lean does not use.

**Run it again:** `K7=… SALTBUILD=… s4/s4-router-at.sh NAME` for the theorems, 30 seconds; `python3 s4/steps_router.py WORK` for the counts, one second, kept:
`logs/steps-router-001.log` (RX4 and the counts of the table above are in it); `K7=… SALTBUILD=… python3 s4/reds_at.py WORK RX1 RX2 RX3` for the controls.

## Limits
- **It is about the x86 model**, and a step is an instruction, not a time. How long an instruction takes on a processor is not a subject of this repository.
- **The 684 is the number for these two programs at any instruction lengths, any room and any return address that `router_at` allows.** Another program has another number; the lemmas that give it
  name no program, but they need code that makes no call into the table and has no fixed-width form `mop`.
- **The unchecked router has a number only where the oracle says DONE** and the sender and the topic are in [0, 4). Outside that, nothing is proved about it.
- For the worlds where the source arithmetic leaves the signed 64-bit range, `router_time` says OVF or the status of the source run, as `router_at` does, where
  the source run returns a value or faults. In the test, 145 worlds of the checked router end OVF: 61 of the first population and 84 of the second.
- That the C file starts the processor in the theorem's start state is checked by a script, not proved (`RESULTS-S4-ROUTER-START.md`).
- RT4's three runs, and its red one, left no log: the author's statement.
- Read by two non-authors at cb50c63e (#173): the statements and the build, and the logs and the numbers. `router_back` is the second reader's proof; the changes after that head are not read.
