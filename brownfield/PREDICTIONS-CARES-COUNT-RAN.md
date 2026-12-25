# PREDICTIONS-CARES-COUNT-RAN: on its premises, the compiled count of c-ares 1.11.0, called at the data addresses where s4/ ran the name writer, comes back with the library's count in the answer cell and the name's cells as they were (row 1135)

Pinned 2026-12-22 by the 352nd vir head, before the first build of `Brownfield/S2B/RanKv.lean` and before the first run of its reds. The count is the first pass of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**NOTHING HERE WAS ELABORATED BEFORE THE PIN.** `RanKv.lean` is written by hand from the texts of `S2B/RanUp.lean` and `S2B/RanEvc.lean`; `attempts/RanKvReds.lean` is cut from it by `tools/mk_ran_kv_reds.py`. No line of either has been seen by Lean. A first build that is red by a slip of proof text is no falsifier. A STATEMENT that has to change is one, and so is a build count over the price.

**The question.** The price of the two passes (a page by another model than this author's; my read of it took its way A) is for one sentence about one machine: the compiled count runs, then the compiled name writer runs in a buffer of the counted size. Step (1) needs the count's run said in raw cells, as the writer's is (`wvu_ran`, `p1_ran`): no store, no layout and no term in the statement but the program. Its first half is done (`cares_count_x86_out_reaches`: the value, and the name's cells). This row is the second half. A reading was written down before it (RESULTS-CARES-COUNT-OUT): the writer's machine at its call already holds the count's two arguments in its first two argument cells, so the count's driver call may be had from the same cells with another `rip`. Nobody had built it.

**The statement that is pinned** (`kv_ran`): nm any list of bytes without a NUL, r any bytes behind its NUL, at most 2^20 cells together; `cntL nm` below 2^31; `ilen` any table of lengths from 1 to 15; a canonical return address; a machine `CalledK (nm ++ 0 :: r) ret0 s`. Then for some number of steps the machine is not stopped, at `ret0`, with the stack pointer at 0x200110100000, the status cell 0, the answer cell `BitVec.ofNat 64 (cntL nm)`, and for every i under the number of the name's cells the cell i of the name holds `(nm ++ 0 :: r).getD i 0`.
`CalledK` is twelve facts: not stopped; `rip` at 0x200080000000, the count's code; four registers; the return address on the stack; the two bound cells; the first two argument cells (the name's address, its number of cells); the name's cells. Nothing is asked of the third and fourth argument cells.

**Asked before this pin, so a record and no prediction (KR1).**
- `tools/open_census.py --dry` on the two files, before any build, found two names of mine that would have meant another declaration: `layU` and `layU_ok`, opened from the namespace of `RanUp.lean`, collide with two of `X86Concrete.lean`. Both are now written with their namespace (3 places). The second run: 23 lines, each one of the module's 23 declarations against its own copy in the tree; 0 collisions.
- The module has 225 lines; its four `#print axioms` lines are 222 to 225. The red has 74 lines; 3 edits, each at an anchor that occurs once; R1's site is line 56 (`h.arg1` at column 20), R2's is line 71, column 2. The red in the tree is byte-equal to the dry one.
- Of eleven new names, ten occur in 0 Lean files of the tree (`git grep -l -w -F`); `callK` occurs in 2, so the lemma is `callKv`.
- `tools/check_generated.py` after the files were written: "modes 55 + diffs 3: 0 not rc 0".
- `cnt_dot` (`GreenCaresOn.lean`): `cntL [92, 46] = 2`. The machine `cpuO` of `CaresOwn.lean` is written with 2 in its fourth argument cell.

| id | prediction |
|---|---|
| KR2 | `Brownfield.S2B.RanKv` is green in at most three builds: `saltbuild EXIT=0`, 0 errors, no `sorry`, no heartbeat limit named (the three `maxRecDepth` options are `RanUp.lean`'s). Its four own axiom lines on propext, Classical.choice and Quot.sound at most. The statements of `CalledK`, `kv_ran`, `calledK_of` and `kv_ran_closed` are those of the pin. |
| KR3 | The reading holds: `calledK_of` is proved field by field from the writer's `Called`, with `rfl` for `rip` and nothing else: the writer's machine at its call, with `rip` at the count's code, is the count's machine at its call. And `callKv` gives the count's `DriverCall` of TWO words in s4/'s layout of four argument cells, with a store of the name's region alone. |
| KR4 | `kv_ran_closed`: on `cpuK` (the machine `cpuO` with `rip` at the count's code) the status cell holds a pattern, the answer cell 0 and the fourth argument cell 2 before the call; the machine comes back at 0x500000 with the status cell 0, the answer cell 2, and 92, 46, 0 in the name's three cells. |
| KR5 | The reds, `attempts/RanKvReds.lean`: `saltbuild EXIT=1`, TWO errors. R1 (the second argument cell claimed as the number of cells plus one): one error at line 56, a type mismatch at `h.arg1`. R2 (the answer claimed as the count plus one, proved by `kv_ran`): one error at line 71, a type mismatch. The two lines and the count are the prediction; the columns and the wording are the less sure part; a timeout in R2's comparison would be a third outcome and is said here as possible. |
| KR6 | No file that was there is edited. |

**Price:** 2 to 3 Lean runs for the green, the reds one more; a stop at 5. Under the hold on large writes: one run at a time under the build lock, started only with 20 GiB or more free, stopped under 15.
**What would show it wrong:** a `DriverCall` of two words that s4/'s layout does not give (then the count needs a layout of its own, as my read of the price feared in its NOTE 3); a statement of the pin that has to change (a premise on the buffer's cells, on the other two argument cells, or a bound under 2^31); an answer that is not the count as a 64-bit word; a mutant green; an axiom beyond the three.
**What it will not say:**
- **Not the two passes on one machine.** The caller's moves between them (the registers, the return address, the argument cells, the size read from the answer cell) and the sentence over both runs are later rows. KR4 says only that the two numbers agree on one name.
- **Nothing of a cell that is not the name's, the status cell or the answer cell.** The count writes on the stack and in the environment.
- **Not that the two codes do not overlap.** The model keeps code outside memory. `baseK` is 2 GiB above the base of the writer's code and 2 GiB under the data; no size of either code is proved here.
- **Not that s4/ ran this program.** No byte of the count has run on a processor; "s4/'s addresses" are the data addresses of its runs of the writer.
- **Nothing of a count of 2^31 or more,** and nothing of what the library does with the count afterwards.
- That R2's sentence is false: the red shows that this proof does not give it.

## A note after the score (2026-12-22, row 1149): two sentences of this pin are wrong as written (this heading said one until row 1152); the pin above is as it was

A non-author read of 2026-12-22 found: "Nothing of a count of 2^31 or more" names a limit that binds nowhere, and "a bound under 2^31" as a thing that would show the pin wrong could be met by no statement that has `hl2`. Under `hl2` (at most 2^20 cells) the count is at most 2^20 + 1, so `hK : cntL nm < 2^31` excludes nothing. The limit that binds is the 2^20 cells. RESULTS-CARES-COUNT-RAN has the arithmetic.
