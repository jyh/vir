# PREDICTIONS-CARES-CODE-AT: on a table of lengths from 1 to 15, each of the three compiled codes of the two passes of c-ares 1.11.0 has an instruction at its base, so the range theorems of row 1138 are not about empty programs (row 1140)

Pinned 2026-12-22 by the 355th vir head, before the first build of `Brownfield/S2B/TwoPassCodeAt.lean` and before the first run of the reds. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**NOTHING HERE WAS ELABORATED BEFORE THE PIN.** The module (120 lines) and the reds (27 lines) are written by hand; no line of either has been seen by Lean. A first build that is red by a slip of proof text is no falsifier. A STATEMENT that has to change is one, and so is a build count over the price.

**The question.** `PKr_range`, `PRu_range`, `PR_range` and `codes_apart` (TwoPassCode.lean, row 1138) are implications over an address WITH an instruction. Nothing in that file says that a program has one: `codes_apart` would hold of three empty programs, and RESULTS-CARES-TWO-PASS says so. Does each program have an instruction, and can Lean say it without building the program's list of instructions?

**The statements that are pinned.** `stub0` is `mov [rbx + 8], rsp` (the 64-bit move of `rsp` to the address `rbx + 8`), the first instruction of the entry stub that the lowering puts in front of every program.
- `PKr_at_base`, `PRu_at_base`, `PR_at_base`: for a table `ilen` with `1 ≤ ilen o ∧ ilen o ≤ 15` for every `o`: the count has at 0x200080000000, and each name writer (without checks, with checks) at 0x200000000000, the instruction `stub0` with the length `S3.blen ilen stub0`. No other premise.
- `PKr_under_base`, `PRu_under_base`, `PR_under_base`: for a table with `ilen o ≤ 15`: the count has no instruction at 0x20007FFFFFFF, and no writer has one at 0x1FFFFFFFFFFF (one byte under the base).
- `writers_none_at_count_base`: on the first premise, neither writer has an instruction at 0x200080000000. `count_none_at_writers_base`: on the first premise, the count has none at 0x200000000000.
- `stub0_len`: at s4/'s table (`S2BRan.S4.ilen`), `S3.blen` of `stub0` is 4. `PKr_at_base_closed`, `PRu_at_base_closed`, `PR_at_base_closed`: the three `_at_base` at that table, with the length written 4.
- Three `example`s: `PKr_range`, `PRu_range` and `PR_range` at s4/'s table, each applied to the closed line of its own program.

**Asked before this pin, so a record and no prediction (CA1).**
- **How `at?` is decided, read from the texts.** `X86.Program.at?` (x86lean's Program.lean) is a search of the program's list of (address, instruction) pairs for the first pair at the address. A program of the lowering is `asm C base (allCode C tbl main)` (s3/S3/Lower3.lean), and `allCode` begins with the entry stub. To DECIDE `at?` at an address by evaluation, Lean has to walk the list as far as the address: one pair at the base, the whole list for an address that has no instruction. The row's stop ("if the kernel has to build the list of instructions, say it as a finding") is therefore a real one for the second kind, and no statement here goes that way.
- **The way taken.** `S3.lower3_placed` (s3/S3/Place3.lean) gives, for a table of lengths of at least 1 and a code under 2^64 bytes, that the entry stub stands at the base (`CodeAt`), and `S3.codeAt_head` (Sim3.lean) reads the first instruction of a placed list. The bound on the code is TwoPassCode.lean's (`bytesK_le30`, `bytesU_le30`, `bytesR_le30`: under 2^30). An address WITHOUT an instruction is never searched: it comes from the range theorem and arithmetic on two numbers.
- **The length 4, by hand from the table's text** (RanUp.lean, `S4.ilen`): a 64-bit move of a register to memory is `2 + eaLen e`; with the base `rbx`, no index, and the displacement 8 (not 0, and within a signed byte) `eaLen` is 1 + 0 + 1.
- `tools/open_census.py` on the module and the reds: 0 findings over 2 files (0 named opens, 13 declarations; the module opens nothing and names every other namespace's declaration by its namespace).
- Of thirteen names that I had chosen (`stub0`, `stub0_len`, `PKr_at_base`, `PRu_at_base`, `PR_at_base`, `PKr_under_base`, `PRu_under_base`, `PR_under_base`, `writers_none_at_count_base`, `count_none_at_writers_base`, `TwoPassCodeAt`, and the two pages' names), each occurred in 0 Lean and 0 markdown files of the tree (`git grep -l -w -F`).
- The module's twelve `#print axioms` lines are 109 to 120. No `set_option` and no `sorry` in either file. The reds' sites: R1 at 13:63 (the `decide`), R2 at 24:61 (the `omega`).

| id | prediction |
|---|---|
| CA2 | `Brownfield.S2B.TwoPassCodeAt` is green in at most three builds: `saltbuild EXIT=0`, 0 errors, no `sorry`, no heartbeat or recursion option in the file. Its twelve own axiom lines on propext, Classical.choice and Quot.sound at most. The statements are those of the pin. |
| CA3 | The three `_at_base` theorems take no premise but the lengths from 1 to 15, and no list of instructions is built: the green build of the module, its imports being built, takes under 60 seconds. |
| CA4 | At s4/'s table the length of `stub0` is 4, and `decide +kernel` evaluates it. |
| CA5 | The reds, `attempts/TwoPassCodeAtReds.lean`: `saltbuild EXIT=1`, TWO errors: one at 13:63 (R1, an instruction of the count one byte under its base: `decide` refuses the equation of the two addresses as false), one at 24:61 (R2, no instruction of the count at its base, by `PKr_under_base`'s proof with the address changed: `omega` does not prove it). The two sites and the count are the prediction; the wording is the less sure part. |
| CA6 | No file that was there is edited. |

**The less sure parts of CA2, named:** that Lean unfolds `S3.entryStub` to its first instruction when `S3.codeAt_head` asks for a list with a head; that the two `rfl` arguments of `S3.lower3_placed` find the table and the main code of each program by unfolding its definition; that the instruction which the lemma gives is, by unfolding, `stub0` with `S3.blen ilen stub0`; that `omega` takes the number of an address from the `decide` line beside it; the rewrite in `count_none_at_writers_base`.

**Price:** the row's: 1 to 3 Lean runs, a stop at 4 (one run for the module, one for the reds, if each is right at once). Under the hold on large writes: one run at a time under the build lock, started only with 20 GiB or more free, stopped under 15.
**What would show it wrong:** a premise that an `_at_base` theorem has to take beyond the lengths; a build that walks a list of instructions (minutes, or the footprint guard); a statement of the pin that has to change; a length other than 4; a mutant green; an axiom beyond the three.
**What it will not say:**
- **One instruction per program, the first of the stub.** Not the second, not one of main, not the last; not the size of any code.
- **Not that a run starts at the base or fetches this instruction.** The runs of rows 1135 to 1139 are theorems of their own; nothing here is about a step.
- **Not the bytes.** 4 is the number in s4/'s table for this instruction; that an encoding of it has four bytes is not a theorem here.
- **Nothing of the two writers against each other:** they stand at the same base and have the same first instruction; they are two compilations of one program.
- **Not one image with both codes** (row 1141 prices that).
- **R1's mutant is proved false by a theorem of the module** (`PKr_under_base`), and R2's by another (`PKr_at_base_closed`: s4/'s table is one with lengths of at most 15); each red shows only that its proof text does not prove the mutant.

## A note after the score (2026-12-22, row 1149): one sentence of this pin is wrong as written; the pin above is as it was

A non-author read of 2026-12-22 found: "under 2^30" is "at most 2^30". `bytesK_le30`, `bytesU_le30` and `bytesR_le30` conclude `≤ 2 ^ 30`; no theorem says "under". RESULTS-CARES-CODE-AT is corrected.
