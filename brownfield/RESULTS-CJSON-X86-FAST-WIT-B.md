# RESULTS-CJSON-X86-FAST-WIT-B: at the one closed text " a", the x86 code of cJSON_Minify's program after the pass of FieldReads.lean reaches a done state where the machine's three words at the text are 97, 0, 0; one text, one store, one machine; green at the first build, and the old buffer's statement is red where pinned (row 1053)

2026-12-24, the 383rd vir head, local branch `row1053`. Predictions pinned at 10fc4aa79529 (PREDICTIONS-CJSON-X86-FAST-WIT-B) before the builds. **Builds 16 and 17 of at most 28: bf-1574, `saltbuild EXIT=0`, and bf-1575, `saltbuild EXIT=1` as a file with a red must.** Each log's header prints the pinned sha256 of its file (`8cceab71f6de9c4b`, `c0c228c65421849f`). bf-1575 was fired after bf-1574's EXIT line was read.

**The limit of this stage, first.** One text, " a"; one store, one layout, one machine: the second witness's. No machine is run: there are a number of steps and a done state, and the theorem names neither. That the three words read 32, 97, 0 at the start is the second witness's `startCjB`, a fact of that machine's memory, and not a clause of a theorem here.

| id | verdict | measured |
|---|---|---|
| B1 | **HOLDS** | bf-1574: `EXIT=0`, `saltbuild COUNTS err=0`, 0 `Built` lines; 0 error lines by the two-order pattern and 0 lines with the word `error` in the log's 4,501 lines |
| B2 | **HOLDS in its text; the site is not in the log** | one line `CLOSED Brownfield.S2BX.R1053F.out_fast_b: the program's facts evaluated; decided: [hEnv, hStk]`. The pin said "at 14:0": a log of a file built alone prints its messages without a position |
| B3 | **HOLDS in its text; the site is not in the log** | the line after it begins `Brownfield.S2BX.R1053F.out_fast_b : ∃ σ' mm ws m',`; the type that follows has `Brownfield.S2BX.sCjB.length + 1`, `Brownfield.S2BX.layCjB`, `Brownfield.S2BX.cpuCjB` and the program with `Brownfield.FR.optT` and `Brownfield.FR.optC`; no arrow stands before the `∃` |
| B4 | **HOLDS; the sites are not in the log** | 2 axiom lines of the file's own, `out_fast_b` and `out_fast_b_stated`, each `[propext, Classical.choice, Quot.sound]`; 0 lines with `sorryAx` |
| B5 | **HOLDS** | bf-1575: `EXIT=1`, `saltbuild COUNTS err=1`; exactly 1 error line, `attempts/CjsonFastWitBReds.lean:35:2: error: Type mismatch`; 0 `Built` lines |
| B6 | **HOLDS; the sites of the four lines are not in the log** | one `CLOSED` line with B2's text for `Brownfield.S2BX.R1053FR.out_fast_b`; 3 axiom lines of the file's own: `out_fast_b` and `stated_K` on `[propext, Classical.choice, Quot.sound]`, `stated_O` on `[propext, sorryAx, Classical.choice, Quot.sound]`. The log's one line with `sorryAx` is that one |
| B7 | **HOLDS** | bf-1574: 28.2 s from the wrapper's start line to its end line; bf-1575: 13.4 s. One lean process each, 1.99 GB of footprint in both (`tools/footprint_guard_all.py`, limit 40 GB, stopped 0) |

**A miss of the pin, in four predictions:** I named line and column for messages that are not errors. A file built alone prints those bare; only an error carries its site. The texts and the counts are as pinned.

## The five doubts
None came about.
1. The kernel read `layCjB`'s buffer size and stub address for the program after the pass: the command went through in both files.
2. `out_fast_b_stated` is accepted with the context and the program written out, with 3 for the length and `[97, 0, 0]` for the SPEC's region; the whole file took 28 s.
3. The red is one `Type mismatch` at the proof term, and no second message.
4. `stated_O`'s axiom line names `sorryAx`.
5. The `#check` line has the form taken from bf-1570.

## What is shown
- `Brownfield.S2BX.R1053F.out_fast_b_stated`, with no hypothesis: there are a source store σ' and a number of steps mm at which the x86 state of the program after the pass, started from the machine `cpuCjB`, is R3-related to a done word state, with words VRel-related to the declared 0, and the CPU's three 8-byte words at json's cells read 97, 0 and 0. The second witness says of the same machine that they read 32, 97 and 0 before the run.
- So `cjson_minify_x86_out_fast` of bf-1573 is about something at a text that the function has to change. `cjson_minify_x86_value_fast` has the same premises and is not called here. bf-1573's closed calls were at "a", which it has only to leave alone.
- The red: the call that proves the statement with `[97, 0, 0]` does not prove it with `[32, 97, 0]`; `stated_K` beside it, the same text in the red's file, is accepted.

## Limits
- **One text, one store, one layout, one machine.** Nothing here speaks of another text, another length word or another layout.
- **The red does not show that no done state holds the old buffer.** The number of steps is under `∃`; the old program's reds file had a green theorem for the stated done state (`stated_N`, bf-1571), and this file has none.
- Nothing bounds or compares the number of steps of the two programs. The 14,043 against 69,047 of bf-1572 counts instructions written.
- `ilen15` counts every instruction as 15 bytes; it is not x86's encoding. The 0 is declared: the C function returns nothing.
- The out clause reads json's three cells at the done state and says nothing of any other cell.
- The tool's seven mutants show that it refuses what it should; they do not read Lean. The tool was run once to write.
- Read by its author alone.

**This stage took 2 builds.** Row 1053 stands at 17 of at most 28.
