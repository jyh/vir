# PREDICTIONS-CJSON-X86-WIT-REDS: the second witness of cJSON_Minify's x86 theorems with the length word written wrong and with the old buffer in the out clause, at the one text " a" (row 1053)

2026-12-24, the 382nd vir head, local branch `row1053`. **Written and committed before build 13 of at most 28 (bf-1571).** The file is `attempts/CjsonWitReds.lean` (179 lines, 11 declarations, sha256 begins `f8f6b4472e75f1b7`), written by `tools/mk_cjson_wit_reds.py` (238 lines) from the text of `Brownfield/S2B/X86WitCjB.lean` (sha256 begins `354ef51936c2db85`, green at bf-1570) and built alone; it has not been elaborated. It imports that module and repeats nothing of it but the lines named below.

**The limit of this stage, first.** One text, " a". A red here is of a proof text or of an argument: it shows that Lean does not accept this text for this statement. No machine is run. In particular nothing here says what the compiled program does on a machine whose length word is wrong.

Four namespaces inside `Brownfield.S2BX.R1053W`:
- **K, two controls.** `stated_K` (line 22): the module's stated theorem under another name, proved by the module's call. `applied_K` (line 31): the same statement, proved by the TEXT of that call (the module writes the call as a definition with no stated type).
- **L, the length word.** `memCjB` (line 49) is the module's memory with ONE change: the second argument word, at env0 + 8, is 2, where the module writes 3 (the two bytes of " a" and the NUL). `cpuCjB` and `repCjB` are the module's lines; they stand in L, so they are of that memory, and every later line of L that names them reads L's.
  - `driverCall_L1` (line 67): the module's driver call, at the length word 3, with its own proof text. **Red.**
  - `driverCall_L2` (line 93): the same proof text with the statement at the length word 2, which this machine holds. Green: the control of the copy, and the true driver call of this machine.
  - `applied_L2` (line 119): the out theorem applied to this machine with `driverCall_L2`. **Red.**
- **O, the old buffer.** `stated_O` (line 137): the module's stated theorem with `[32, 97, 0]`, the three words of the START, in the out clause where the module has `[97, 0, 0]`; proved by the module's call. **Red.** At this text the old buffer is not the SPEC's; at the first witness's text it was, and no red could be had there.
- **N, one green more.** `not_old` (line 153): of any memory, if the three words at the text read 97, 0, 0 then they do not read 32, 97, 0. `stated_N` (line 160): the stated theorem with that as a fourth clause of the same done state.

| id | prediction |
|---|---|
| R1 | bf-1571: `saltbuild EXIT=1` |
| R2 | exactly 3 error lines, all in this file: line 87 (`driverCall_L1`), line 127 (`applied_L2`) and line 143 (`stated_O`). None in K (lines 16 to 41), none in N (lines 147 to 169), none at L's `repCjB` (63, 64) or at `driverCall_L2` (93 to 116) |
| R3 | 87:74 is the `decide` of the second argument word: "Tactic `decide` proved that the proposition … is false", the proposition being a read of 8 bytes at env0 + 8 set equal to `3#64`. 127:78 is the argument `driverCall_L2`: an `Application type mismatch`, its type with the word 2 where the theorem asks for `BitVec.ofNat 64 (sCjB.length + 1)`. 143:2 is the call's name: a `Type mismatch`, the call's type with `(CJM.region sCjB outCjB).getD i 0` where the statement has `[32, 97, 0].getD i 0` |
| R4 | 9 axiom lines, one for each `#print axioms`. `stated_K`, `applied_K`, L's `repCjB`, `driverCall_L2`, `not_old` and `stated_N`: no axiom, or axioms among `propext`, `Classical.choice`, `Quot.sound`; none names `sorryAx`. `driverCall_L1`, `applied_L2` and `stated_O`: each line names `sorryAx` |
| R5 | 0 `Built` lines: the file imports X86WitCjB alone, which bf-1570 built, and no source of the library has changed since |

**For each change, what reaches it.** The changed word of L's memory is read by one field of the driver call of twelve, `words`, at its second arm (line 87, and line 113 in the control); the other eleven fields, and `repCjB`, read other addresses or none, and I predict them green on L's machine in both copies. The changed list of O is read at the cells 0 and 1 (32 for 97, 97 for 0); at the cell 2 both lists hold 0, and a statement that differed there alone could not be told apart.

**Where I am least sure.**
1. `applied_K`. The module never states a type in front of the call's text. With one, Lean may compare the stated type with the theorem's conclusion before it has read every argument. I expect it to pass as the module's stated theorem does. If line 37 to 39 is red, the control is lost and `applied_L2`'s red says nothing.
2. `stated_O`. The two types differ in one list under two `∃` and a `∀`. Before Lean reports the mismatch it may unfold definitions on both sides, and a limit may stop it first: then line 143 carries another message, or line 137 a second one (a swapped statement added such a timeout once, bf-680), and R2 or R3 fails there.
3. N's two proofs are written in the tool, not taken from a built file. `not_old` joins the two hypotheses at the cell 0 by `Eq.trans` and asks the kernel to decide that two 64-bit words differ. `stated_N` asks Lean to find the memory from `h3` in `not_old _ h3`.
4. R4's three `sorryAx` lines. A failed theorem has printed "does not depend on any axioms" before (bf-680). In `applied_L2` and `stated_O` the whole proof is refused, so the line may name `sorryAx` and nothing else.
5. R3's wording. Lean prints `BitVec.ofNat 64 2` as `2#64` in the forms I have seen; inside L it may print L's names with or without their namespace.
6. L's three declarations have the names of the module's. If Lean read the module's machine in the copied lines, `driverCall_L1` would be green and `driverCall_L2` red at 113:74. The pin is the other way round: that is how the build tells which machine was read.

## What the reds would and would not show
- `driverCall_L1`: of the machine that holds 2, the statement "the second argument word is 3" is refused by the kernel's evaluation of the memory. It exercises one field of the driver call; the control beside it (the same text, the word 2) shows that nothing else in that proof text depends on the word.
- `applied_L2`: the out theorem's premise names the length word as the text's length and 1, which is 3 here; the true driver call of a machine that holds 2 is not that premise, so the theorem does not speak of that machine. **It does not show that the program fails there.** Whether it faults, stops with a resource exit or reaches a done state is not run and not stated.
- One wrong value is tried, 2, a word that is too small. A word that is too large (4) is not in the file.
- `stated_O`: the module's call does not prove the statement with the old buffer. By itself that is a fact about the call. `stated_N` adds what the red cannot: at the done state that the stated theorem names (the same σ', the same number of steps), the old buffer's clause is false.
- **Neither shows that no done state holds the old buffer.** The number of steps is under `∃`; a statement with the old buffer could name another number, and no theorem here says that a done state stays as it is.
- K shows that the copying, and a stated type in front of the call, change nothing. It is not a second proof.
- One text, one store, one layout; ilen15 is a counting, not x86's encoding. The second witness's limits stand.

## What was measured before this pin (no Lean ran)
- The tool's `build`, called twice, gives one text, and the file in the tree is that text (one sha256, by a scratch script that loads the tool).
- Seven mutants of the tool, each one replaced text, each refused and wrote nothing: a length needle that the module does not hold; the arm of the third word for the second; a list that the stated theorem does not hold; the new word equal to the old; a call argument found three times; the new length equal to the old; a block head found 17 times. Two controls of that run did not refuse, as they should not: the tool as it is, and a new length of 5 (another file, which the sha256 above would tell).
- `tools/prebuild.py bf-1571` on the file: the log's name is free; 0 findings of opened names; no name twice in 283 modules (19 older than their source). Its `generated` check is refused as before, on the same 2 modes (`mk_closed`, `mk_fast`, which wait for the fast form).
- Read whole by me after it was written, against the module's lines 194 to 242 and 287 to 301.

## Wrong if
The file that bf-1571 builds has another sha256 than the one above (the log's header prints it); the tool, at the commit that holds the log, writes another file; the predictions' commit is not an ancestor of the commit that holds bf-1571's log; a line that the tool copies differs from the module's in more than the one place named for it (the tool counts the differing lines and refuses another count).
