# RESULTS-CJSON-X86-WIT-REDS: at the text " a", a claimed length word of 3 is refused of a machine that holds 2, that machine's true driver call is not the out theorem's premise, and the module's call does not prove the old buffer; the three reds are red where pinned and the six other declarations are green (row 1053)

2026-12-24, the 382nd vir head, local branch `row1053`. Predictions pinned at b6f8ce47 (PREDICTIONS-CJSON-X86-WIT-REDS) before the build. **Build 13 of at most 28: bf-1571, `saltbuild EXIT=1`, as a file with reds must.** The log's header names the file by the sha256 that the predictions give (`f8f6b4472e75f1b7`).

**The limit, first.** One text, " a". No machine is run. Each red is Lean's refusal of one proof text or one argument. **Nothing here says what the compiled program does on a machine whose length word is wrong**, and nothing here shows that no done state holds the old buffer.

| id | verdict | measured |
|---|---|---|
| R1 | **HOLDS** | `EXIT=1` |
| R2 | **HOLDS** | 3 error lines (`saltbuild COUNTS err=3`, and 3 by the two-order pattern), all in the file: lines 87, 127 and 143. None in K, none in N, none at L's `repCjB`, none at `driverCall_L2` |
| R3 | **HOLDS** | 87:74: "Tactic `decide` proved that the proposition `cpuCjB.mem.readN (layCjB.env0 + BitVec.ofNat 64 (8 * 1)) 8 = 3#64` is false". 127:78: `Application type mismatch`, the argument `driverCall_L2`; its type has `[scaleLay p0Z, 2#64]`, the expected type `[scaleLay p0Z, BitVec.ofNat 64 (sCjB.length + 1)]`, and nothing else differs in the two types that Lean prints. 143:2: `Type mismatch`, `cjson_minify_x86_out_reaches_b`; its type has `(CJM.region sCjB outCjB).getD i 0`, the statement `[32, 97, 0].getD i 0` |
| R4 | **HOLDS** | 9 axiom lines. `stated_K`, `applied_K`, L's `repCjB`, `driverCall_L2` and `stated_N` on `[propext, Classical.choice, Quot.sound]`; `not_old` on `[propext, Quot.sound]`. `driverCall_L1`, `applied_L2` and `stated_O` each on `[propext, sorryAx, Classical.choice, Quot.sound]`. The log has 3 lines with `sorryAx` |
| R5 | **HOLDS** | 0 `Built` lines; the import was replayed (1018 jobs) |

## The six doubts
None came about.
1. `applied_K` is green: a stated type in front of the call's text changes nothing.
2. `stated_O`'s mismatch was reported with no timeout and no second line.
3. `not_old` and `stated_N` are green at their first build.
4. Each of the three failed theorems prints `sorryAx`; in `applied_L2` and `stated_O` the other three axioms are printed too.
5. Lean prints the word 2 as `2#64`, and L's machine as `cpuCjB` with no namespace.
6. `driverCall_L1` is red and `driverCall_L2` is green: the copied lines read L's machine, not the module's.

## Not predicted
- At line 143 the two types that Lean prints differ in TWO places: the bound (`i < sCjB.length + 1` in the call's type, `i < 3` in the statement) and the list. The message does not say which one Lean refused. `stated_K` has the same two bounds and is green, so the bound is accepted and the list is what is left; that is a reading of the control, not a line of the message.
- 2 warnings of this file, both of Lean's linter: an unused `simp` argument at 86:25 and at 112:25, the first arm of `words` in each copy, as in the module (line 233 there).
- The first call of the build named no build wrapper and ended before it made a log (it said that it did not find the wrapper; no number spent); the build was fired again with the wrapper named. Between the two, nothing of the file or of the pin changed (the sha256 above was read before each).

The file's one lean process peaked at 0.32 GB of physical footprint (`tools/footprint_guard_all.py`, limit 40 GB: watched 1 process, stopped 0, 92 rounds; the guard's output for this build is not in the repository).

## What is shown
- **The length word, two ways.** On a machine that differs from the module's in that one word (2 for 3):
  - the module's driver call, with its own proof text, fails at the second argument word and nowhere else; the same text with 2 in the statement is accepted. So the driver call's `words` field reads that word from the machine's memory, and the other eleven fields do not depend on it.
  - the out theorem does not take that machine's true driver call: it asks for the word `sCjB.length + 1`. So the theorem's conclusion is not stated of a machine whose length word is 2.
- **The old buffer.** The module's call does not prove the stated theorem with 32, 97, 0 in the out clause. And one theorem more, green: `stated_N` says there is a done state (a σ' and a number of steps, both under `∃`) at which the three words read 97, 0, 0 **and do not read 32, 97, 0**. The second clause follows from the first by `not_old`, so it says nothing more of done states.

## Limits
- **No machine is run.** Whether the program faults, takes a resource exit or reaches a done state when the length word is 2 is not stated by any line here. The red at 127 is of a premise, not of a behaviour.
- One wrong value, 2 (too small). 4 was not tried.
- **Neither `stated_O`'s red nor `stated_N` shows that NO done state holds the old buffer.** The number of steps is under `∃`; no theorem here says that a done state stays as it is.
- The reds change a statement or an argument. A program that is wrong is not among them: the compiled code is the module's in every declaration.
- K shows that the copying changes nothing. It is not a second proof.
- One text, one store, one layout; ilen15 is a counting of instruction lengths, not x86's encoding. The second witness's limits stand.
- The generator's refusals were tried with seven changed texts before the pin. Its count of differing lines has no changed copy of its own.
- `check_generated` still reads 2 modes not rc 0 on this branch (`mk_closed`, `mk_fast`, which wait for the fast form; a tool's output, it is not in the repository).
- Read by its author alone.

**The witness stage took 3 builds** (bf-1569, bf-1570 green; bf-1571 the reds). Row 1053 stands at 13 of at most 28; what is left of it is the fast form.
