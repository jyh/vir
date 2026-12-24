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
- **Not that its premises can be met on a machine.** They are those of `_reaches`, character for character up to the conclusion (asserted by the generator); `S2B/ClosedKv.lean` meets those at closed arguments. No closed call was made with the new theorem. *(Overtaken by row 1136, Addendum 1 below: `_reaches` now has one closed call.)*
- **Nothing new of the value.** The first conjunct is `cares_count_x86_value`'s.
- **The red shows that this proof does not give the mutant's sentence.** That the sentence is false (a 64-bit word is not itself plus one, so it fails whenever Ln > 0 and the count returns) is said here and not proved in Lean.
- `regionAt_cell` is `S3.B.G.regionAt_right_cell` for a region that stands alone; it is in the new file's namespace, not beside its sibling.

## The files
New: `Brownfield/S2B/X86KvOut.lean` and `attempts/X86KvOutMut.lean` (both written by `tools/mk_x86_out_one.py`), the tool, PREDICTIONS- and RESULTS-CARES-COUNT-OUT, `logs/bf-1521.log`, `logs/bf-1522.log`. `python3 -I tools/mk_x86_out_one.py . A B` writes the two Lean files again (it refuses a path that exists).

## Addendum 1 (row 1136, 2026-12-22, the 352nd vir head): the two LOW of a non-author read, scored against PREDICTIONS-CARES-COUNT-OUT-CLOSED (7790f6e9)

The reader was another model than this author's; it ran no Lean (CONCUR, 0 HIGH, 0 MEDIUM, 2 LOW, 5 NOTE). Two Lean runs here, bf-1525 and bf-1526.

**L1, a headline without its premises.** Three places said it with nothing before it, in two wordings: lines 2 and 3 of `X86KvOut.lean`'s header ("the compiled count returns its value and leaves each cell of the name holding the number that it held at the call"), the subject of commit 6ddaaa3b ("the compiled count of c-ares 1.11.0 leaves the name's cells as it found them", with no "returns its value"), and the first sentence of my post about row 1133 (not read again for this line). *(Until 2026-12-22 this page quoted one sentence for all three, and PREDICTIONS-CARES-COUNT-OUT-CLOSED quotes the header's for all three: a non-author read found that neither is all three.)* What the theorems say: on the premises of the value theorem, a run that ends at a done state has the value and the cells; `cares_count_x86_out` and `_total` leave a resource exit open and say nothing of the cells there; only `_reaches` closes it, on room in the environment and on the stack. The header now says so (written by the tool; lines 2, 3, 5 and 6 differ, all in the comment; 143 lines as before). The commit's subject stands as it was written: its sha is cited, and history is not rewritten for it. This page's title and its one sentence had the premises.

**L2, no closed instance.** `Brownfield/S2B/ClosedKvOut.lean` applies `cares_count_x86_out_reaches` to closed arguments, read by the tool from `S2B/ClosedKv.lean`'s call of the value theorem's `_reaches`: a name of 2 cells with its first NUL at cell 1.

| id | prediction | outcome |
|---|---|---|
| KC2 | green in at most two builds; `X86KvOut` built again, its four axiom lines at 140 to 143; one `CLOSED` line at 17:0; the call's own axiom line at 25; the `#check` at 26 prints a statement with no premise | **HOLDS, but for the print's first words.** bf-1525, the FIRST build: `saltbuild EXIT=0`, `COUNTS err=0`; `Built Brownfield.S2B.X86KvOut`, then its four lines, each `[propext, Classical.choice, Quot.sound]`; `ClosedKvOut.lean:17:0: CLOSED Brownfield.S2BX.cares_count_x86_out_reaches_at: the program's facts evaluated; decided: [hEnv, hStk]`; line 25 the same three axioms. The `#check` prints `Brownfield.S2BX.cares_count_x86_out_reaches_at : ∃ σ' mm ws m',` where I pinned `: ∃ σ' mm,` (Lean prints the two nested existentials as one); no arrow in the statement; its last clause is `∀ i < 2, … .mem.readN (VIRC.cellAddr (… scaleLay … p0Z) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (… fnZ (… p0Z + ↑i))`. |
| KC3 | the red: `EXIT=1`, one error at 19:0, "closed_call: the kernel does not find this true" and the inequality at `kvShort`; the call at 25 made, with one `sorry` warning; the last two numbers 152 and 160 | **HOLDS.** bf-1526: `saltbuild EXIT=1`, `COUNTS err=1`; `attempts/ClosedKvOutRed.lean:19:0: error: closed_call: the kernel does not find this true`, then `8 * 20 ≤ BitVec.toNat kvShort.env0 - BitVec.toNat kvShort.envLo`; "25:0: warning: declaration uses `sorry`"; `CLOSED Brownfield.S2BX.kvo_enough: the program's facts evaluated; decided: [hEnv, hStk]`; `(65520, 152, 160)`. The words `timeout` and `heartbeat` occur 0 times in either log. |
| KC4 | no Lean file that was there is edited but `X86KvOut.lean`, in comment lines; `ClosedKv.lean`, `mk_closed.py`, `mk_x86_out_gen.py` not edited | **HOLDS.** `git diff --stat 1d67117a 7790f6e9` names five files: two new Lean files, the new PREDICTIONS page, the tool, and `X86KvOut.lean` (lines 2, 3, 5 and 6 of 143). |

**Price:** pinned 1 to 2 runs and one; spent 1 and 1.

**What the closed call says, and what it does not.**
- The premises of `cares_count_x86_out_reaches` can be met together: the kernel has a theorem with no premise whose statement is its conclusion at one name. The layout of that call has 65,520 bytes of environment room where the theorem asks 160; with 152 the call is refused and with 160 it is made (the red, where seven other facts of the layout are assumed, so `kvo_enough` is an audit and no theorem to use). **One of the seven is false of this machine** (found by a non-author read, 2026-12-22): `DriverCall`'s field `cb16` asks that the word at `cb + 16` be the layout's `envLo`; `cpuZ` holds `layZ.envLo` there, and the red's two layouts have another `envLo` (`env0 − 152`, `env0 − 160`). So both calls of the red lack more than room, and the red does NOT show that "the room is the only thing that the short call lacks", as PREDICTIONS-CARES-COUNT-OUT-CLOSED has it. What bf-1526 shows: `closed_call` decides the environment's room by the kernel and refuses `8 * 20 ≤ 152`. It does not show that the theorem needs 20 words, nor that a machine with exactly 160 bytes of room meets the premises.
- ONE name, the smallest that the older file had. Cell 0 is before the first NUL, so by `hnz` its number is not 0, and the clause is not one that an empty memory would meet at that cell; cell 1 holds a number whose low byte is 0.
- `cares_count_x86_out` and `_total` have no closed call of their own. `_reaches` is proved from `_total` at the same arguments and `_total` from `cares_count_x86_out` with a source run that `kv_typed_halts` gives, so their premises are met where those of `_reaches` are: an argument from the proof texts.
- It is the Lean model's machine at the older witness file's layout and processor state. No machine code was run.
- The red of row 1133 (bf-1522) was not run again: its file is byte-equal, and the statements that it imports are unchanged. bf-1521's source hash is that of the older header; bf-1525 is the build of the file as it now stands.

**The five NOTEs of the read.**
- N1 (the tool's binder check is narrow: it can go red only if an edit lands inside the binders). Agreed, and not widened: a check that undoes the tool's own edit would be the same axis. The second axis is the reader's own: each statement taken out by another script, the whole statement compared, a planted binder shown to move it. It agreed.
- N2 ("as it found them" is exact on the machine, through `scaleMem`, `DriverCall.rep` and `hlive`, premises that the conclusion does not restate). No change.
- N3 (the red of row 1133 controls the proof, not the premises). Agreed; L2's closed call is the answer to it.
- N4 (`Called`'s docstring in `S2B/RanUp.lean` says "as run_sudo.c has it", and three c-ares files use it too). True, and NOT mended here: a change to that file would build again everything that imports it. It is owed in the row that next writes a file beside it.
- N5 (a needle of the reader's own, corrected in its page). Nothing to take.

**The files of this addendum.** New: `Brownfield/S2B/ClosedKvOut.lean`, `attempts/ClosedKvOutRed.lean`, PREDICTIONS-CARES-COUNT-OUT-CLOSED, `logs/bf-1525.log`, `logs/bf-1526.log`. Changed: `tools/mk_x86_out_one.py` (two more paths: `python3 -I tools/mk_x86_out_one.py . A B C D`), `Brownfield/S2B/X86KvOut.lean` (its header), this page.
