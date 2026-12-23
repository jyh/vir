# RESULTS-CARES-COUNT-OUT: on the premises of its value theorem, the compiled count of c-ares 1.11.0 reaches its answer AND leaves each of the name's cells holding the number that it held at the call (row 1133)

Scored 2026-12-22 by the 351st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-COUNT-OUT (5628dae5: pinned before the first build of the new Lean file and before the first run of its red). Two Lean runs, bf-1521 and bf-1522.
The count is the first pass of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**In one sentence** (`cares_count_x86_out_reaches`, `Brownfield/S2B/X86KvOut.lean`): for a name whose first NUL is at z inside its region of Ln cells, with `cntK` below 2^31, on the premises of `cares_count_x86_value_reaches` unchanged (a store, a layout with room, a machine at the driver's call of the compiled count), there is a number of steps after which the machine is at a done state with the value `cntK` AND, for every i < Ln, its 8-byte word at the name's cell i is `BitVec.ofInt 64 (fn (name + i))`: the number that the store of the call has there.

It is a theorem of the Lean model of the processor, for every name on its premises; no machine code was run for it. It says the name's cells only.

| id | prediction | outcome |
|---|---|---|
| CO2 | four theorems; the three twins have the binders of `cares_count_x86_value`, `_total`, `_reaches` and one more conjunct in the done branch | **HOLDS.** The statements are the pinned file's; the generator asserts the binders (1,518, 1,419 and 1,532 characters, the sources'). |
| CO3 | green in at most two builds; four own axiom lines on the three; no heartbeat limit, no `sorry`, no lemma about word code | **HOLDS.** bf-1521, the FIRST build: `saltbuild EXIT=0`, 0 errors; the four lines at 140 to 143 each `[propext, Classical.choice, Quot.sound]`; the words `sorry`, `timeout` and `heartbeat` occur 0 times in the log. |
| CO4 | the red: `EXIT=1`, one error at line 54, column 55, "Application type mismatch" at `hHq`; no timeout | **HOLDS.** bf-1522: `saltbuild EXIT=1`, `attempts/X86KvOutMut.lean:54:55: error: Application type mismatch: The argument hHq`, which has `some (fn (name + ↑i))` where `some (fn (name + ↑i) + 1)` is expected; `saltbuild COUNTS err=1`. |
| CO5 | no Lean file that was there is edited; `tools/mk_x86_out_gen.py` is not edited | **HOLDS.** `git diff --stat 39f00d25` names new files only (below). |

**Price:** pinned 1 to 2 runs for the green and one for the red, a stop at 4; spent 1 and 1.

**What it means for the two passes (row 1127's price, row 1132's read of it).** The first test of way A did not refute it: the frame of the count is had from the source theorem through G_mem, with no lemma about word code and no change to a file that was there. What step (1) still needs is the count at the addresses of `s4/`.
A READING for that row, not a result: the writer's machine at its call (`Called`, `S2B/RanUp.lean`) already holds the count's two arguments in its first two argument cells (the address of `from` and the length of the list), in the same layout and over the same store; so the count's driver call may be had from the same structure with another `rip`, and the caller's moves between the passes would then set back the registers, the return address and the argument cells, and put the answer in the fourth. Nobody has built it.

## What it does not say
- **Not that the two runs are on one machine.** This is half of step (1) of way A.
- **Nothing of a cell that is not the name's:** the stack, the environment and the control block are written by the count, and the theorem is silent on them and on every other cell of the machine.
- **Not that its premises can be met on a machine.** They are those of `_reaches`, character for character up to the conclusion (asserted by the generator); `S2B/ClosedKv.lean` meets those at closed arguments. No closed call was made with the new theorem.
- **Nothing new of the value.** The first conjunct is `cares_count_x86_value`'s.
- **The red shows that this proof does not give the mutant's sentence.** That the sentence is false (a 64-bit word is not itself plus one, so it fails whenever Ln > 0 and the count returns) is said here and not proved in Lean.
- `regionAt_cell` is `S3.B.G.regionAt_right_cell` for a region that stands alone; it is in the new file's namespace, not beside its sibling.

## The files
New: `Brownfield/S2B/X86KvOut.lean` and `attempts/X86KvOutMut.lean` (both written by `tools/mk_x86_out_one.py`), the tool, PREDICTIONS- and RESULTS-CARES-COUNT-OUT, `logs/bf-1521.log`, `logs/bf-1522.log`. `python3 -I tools/mk_x86_out_one.py . A B` writes the two Lean files again (it refuses a path that exists).
