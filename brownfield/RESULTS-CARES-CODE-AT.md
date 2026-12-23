# RESULTS-CARES-CODE-AT: on a table of lengths from 1 to 15, each of the three compiled codes of the two passes of c-ares 1.11.0 has an instruction at its base, so the range theorems of row 1138 are not about empty programs (row 1140)

Scored 2026-12-22 by the 355th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-CODE-AT (3db16656: pinned before the first build of the module and before the first run of the reds). Two Lean runs, bf-1535 and bf-1536.
The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**In one sentence** (`PKr_at_base`, `PRu_at_base`, `PR_at_base`, `Brownfield/S2B/TwoPassCodeAt.lean`): for every table of instruction lengths with each length from 1 to 15, the compiled count has at 0x200080000000, and the compiled name writer (without checks, and with checks) has at 0x200000000000, the instruction `mov [rbx + 8], rsp` with the table's length for it: the first instruction of the entry stub that the lowering puts in front of every program.

It is a theorem of the Lean model, about a list of (address, instruction) pairs; no machine code was run for it and no byte of an encoding is in it. It says ONE instruction of each program. With it, the three range theorems and `codes_apart` of TwoPassCode.lean (row 1138), which are implications over an address with an instruction, each have an address at which their premise is met.

| id | prediction | outcome |
|---|---|---|
| CA2 | the module green in at most three builds; twelve own axiom lines on the three at most; no `sorry`, no heartbeat or recursion option; the pinned statements | **HOLDS, at the FIRST build.** bf-1535: `saltbuild EXIT=0`, `COUNTS err=0`; `Built Brownfield.S2B.TwoPassCodeAt (8.2s)`, the one `Built` line of the run (1042 jobs). Its twelve own axiom lines, 4700 to 4711 of the log: eleven on `[propext, Classical.choice, Quot.sound]`, `stub0_len` on `[propext]`. The words `sorry`, `timeout` and `heartbeat` occur 0 times in the log. The file is the pin's (`git diff --quiet 3db16656 -- Brownfield attempts tools` rc 0 at the score). |
| CA3 | the three `_at_base` theorems take no premise but the lengths from 1 to 15; no list of instructions is built: the module's green build under 60 seconds | **HOLDS.** By text: each of the three has the one hypothesis `h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15`. 8.2 seconds for the module, its imports being built. |
| CA4 | at s4/'s table the length of `stub0` is 4, and `decide +kernel` evaluates it | **HOLDS.** `stub0_len` is green; its axiom line names `propext` alone. |
| CA5 | the reds: `EXIT=1`, two errors, at 13:63 (`decide` refuses the equation of the two addresses) and at 24:61 (`omega` does not prove it) | **HOLDS, count, sites and kinds.** bf-1536: `saltbuild EXIT=1`, `COUNTS err=2`. R1: `attempts/TwoPassCodeAtReds.lean:13:63: error:` the tactic `decide` "proved that the proposition 35186519572479 = 35186519572480 is false" (the two numbers are 0x20007FFFFFFF and 0x200080000000). R2: `24:61: error: omega could not prove the goal: No usable constraints found`. |
| CA6 | no file that was there is edited | **HOLDS.** `git diff --name-status da430f90` at the score names files with `A` only. |

**Price:** pinned 1 to 3 runs, a stop at 4; spent 2.

**What is new.**
- **The codes are not empty, and Lean says it without building a list of instructions.** `S3.lower3_placed` (the lowering's placement lemma) puts the entry stub at the base when every length is at least 1 and the code is under 2^64 bytes; the bound is row 1138's (under 2^30). `S3.codeAt_head` reads the stub's first instruction. Nothing is searched.
- **An address WITHOUT an instruction is said by the range theorem, not by a search.** `PKr_under_base`, `PRu_under_base`, `PR_under_base`: one byte under its base no program has an instruction. To decide that by evaluation Lean would have to walk the whole list; here it is the range theorem and a comparison of two numbers.
- **`codes_apart` at two addresses.** `writers_none_at_count_base`: at 0x200080000000 the count has an instruction and neither writer has one. `count_none_at_writers_base`: at 0x200000000000, where each writer has one, the count has none.
- **At s4/'s table:** `PKr_at_base_closed`, `PRu_at_base_closed`, `PR_at_base_closed`, with the length 4; and three `example`s that apply `PKr_range`, `PRu_range` and `PR_range` each to the closed line of its own program.
- **What row 1140 asked first** (can the kernel decide `at?` on a compiled program?): at the base it would search one pair; at an address with no instruction, the whole list. No statement of this module goes either way, so the question of the kernel's cost does not arise for them. It stays open for anyone who wants `at?` at an address inside main.

## What it does not say
- **One instruction per program, the first of the stub.** Not the second, not one of main, not the last; not the size of any code (2^30 is a number that each is under).
- **Not that a run starts at the base or fetches this instruction.** The runs of rows 1135 to 1139 are theorems of their own. (A model with no instruction at `rip` halts, so a run that comes back elsewhere without a halt had an instruction to fetch: that is my reading of the model's step, and no theorem of the tree states it. This module says it of the programs directly, for every table, with no run.)
- **Not the bytes.** 4 is the number in s4/'s table for this instruction; that an encoding of it has four bytes is not a theorem here.
- **Nothing of the two writers against each other.** They stand at the same base and have the same first instruction; they are two compilations of one program.
- **Not one image with both codes** (PRICE-CARES-ONE-IMAGE.md, row 1141, prices that).
- **The under-base lines are one address each.** That NO address under the base has an instruction is `PKr_range` itself, read the other way; the three lines are instances.
- **The reds.** R1's mutant (an instruction of the count at 0x20007FFFFFFF) is proved false by `PKr_under_base`, and R2's (no instruction of the count at its base, for every table with lengths of at most 15) by `PKr_at_base_closed`. Each red shows only that its proof text does not prove its mutant: R1's text reaches the mutant only through the equation of the two addresses, which `decide` refuses; R2's `omega` finds no constraint, because at the base both bounds of the range are true.
- **Whether `omega` needs the `decide` line beside it** (a less sure part of CA2): not shown. R2's message suggests that `omega` evaluates the number of a written address by itself; the line stays.
- **READ BY NOBODY BUT ITS AUTHOR.**
