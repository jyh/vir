# RESULTS-CJSON-X86-WIT-B: at the one closed text " a", cJSON_Minify's compiled code reaches a done state where the machine's three words at the text are 97, 0, 0, and they were 32, 97, 0 at the start; one text, one store, one machine; green at the first build (row 1053)

2026-12-24, the 381st vir head, local branch `row1053`. Predictions pinned at 7d4b21e5 (PREDICTIONS-CJSON-X86-WIT-B) before the build, and before the first witness's build. **Build 12 of at most 28: bf-1570, `saltbuild EXIT=0`.** It was fired after bf-1569's `EXIT=0` (the first witness, RESULTS-CJSON-X86-WIT-A; its file did not change, so this file was not regenerated). The file that was built has the pinned sha256 (it begins `354ef51936c2db85`), read before the build.
*Note of 2026-12-24, after a read by two non-authors and before this branch was published: on this page "cJSON_Minify's compiled code" is the code that VIR compiles from T's hardened term of the function in cJSON v1.7.10 (pointer-move checks added, the result declared 0), in the layer's x86 model: not a C compiler's output, not bytes, no run on hardware; the step from the C to the term is not a theorem. "The machine" is that model's state.*

**The limit of this stage, first.** ONE text: a space and "a". A program that moves every byte one cell down and writes a NUL meets the conclusion here too. Nothing is said of a second text, of a comment, of a string, or of any cell other than the text's three.

| id | verdict | measured |
|---|---|---|
| V1 | **HOLDS** | `EXIT=0`, `saltbuild COUNTS err=0`; 0 error lines by the two-order pattern and 0 lines with the word `error` in the log's 4,253 lines |
| V2 | **HOLDS** | 1 `Built` line: `Brownfield.S2B.X86WitCjB` (7.6 s), job 1018 of 1018 |
| V3 | **HOLDS** | 35 axiom lines from X86WitCjB.lean: `textCjB` and `miniCjB` on no axiom; `rngCjB` on `[propext]`; `dCjB` on `[propext, Quot.sound]`; the other 31 on `[propext, Classical.choice, Quot.sound]`. The log has 0 lines with `sorryAx` |
| V4 | **HOLDS in what it says, not in its letters** | the `#check` line prints `cjson_minify_x86_out_reaches_b` with a type that begins `∃ σ' mm ws m',` and has no arrow before it: no premise is left. The pin quoted the beginning as `∃ σ' mm,`, as the first witness's pin did; Lean prints the four bound names in one list. This was known from bf-1569 before this build, and the pin was not changed |

## The nine doubts
None came about.
1. `startCjB` is accepted by `decide +kernel`: the machine's three 8-byte words at the text read 32, 97 and 0 before the run.
2. `regionCjB0`, 3. `liveCjB_rng` and the `rep` field of `driverCallCjB0`, 4. `CjB.region_setW`, 5. `needMainCjB`, `needTblCjB`, `stubCjB`, and 6. the kernel's lookups in the store: all accepted.
7. `cjson_minify_x86_out_reaches_b_stated` is accepted with the three cells written as `[97, 0, 0]` and the bound as `i < 3`: its proof is the name of the unstated call alone, so Lean unfolded the SPEC's region at this text to that list while it compared the two types.
8. No premise was red, so no count of errors was multiplied.
9. No import was built again.

The build's one lean process peaked at 0.30 GB of physical footprint (`tools/footprint_guard_all.py`, limit 40 GB: watched 1 process, stopped 0, 18 rounds; the guard's output for this build is not in the repository).

## Not predicted
- 9 warnings of this file: 8 of Lean's linter, one for each of the eight calls ("Definition … is a proposition; use `theorem` instead of `def`", lines 255 to 286), as in the first witness; and one unused `simp` argument at line 233 (`List.getElem_cons_succ`). The log has 481 warnings in all, the others replayed from imports.

## What is shown
- **At one text that the function shortens, the eight theorems of cJSON's x86 chain are met, and the out theorem's buffer is not the buffer at the start.** Two theorems of the one file, neither with a hypothesis:
  - `startCjB`: in the machine cpuCjB, the three 8-byte words at the text read 32, 97, 0.
  - `cjson_minify_x86_out_reaches_b_stated`: there are a source store σ' and a number of steps mm at which the x86 state of the compiled program, run from cpuCjB, is R3-related to a done word state, with words VRel-related to the declared 0, and the three words at the text read 97, 0, 0.
  So two of the three words differ between the start and that done state, and the three at the done state are the SPEC's.

## Limits
- **One text** (the bold paragraph above). No comment, no string, no escape, no second white-space byte.
- One store, one layout, one machine. Nothing bounds the number of steps; mm and σ' are under `∃`. Nothing is said of what the run does between the start and the done state.
- ilen15 counts every instruction as 15 bytes. It is not x86's encoding; the bytes of the program are another row's object.
- The out clause reads the CPU's memory in the text's three cells. Nothing is said of any other cell.
- The 0 is declared: the C function returns nothing.
- **This stage has no red.** A witness with the length word written wrong, and one with the old buffer in the out clause (which at this text is not the SPEC's), are owed.
- `check_generated` still reads 2 modes not rc 0 on this branch (`mk_closed`, `mk_fast`), read again before this build by `tools/prebuild.py bf-1570` on the two witness files, which refused on that check alone (a tool's output; it is not in the repository).
- The file's first form is an agent's; it was read whole by the 377th head, who changed four proofs in the tool. The results page is read by its author alone.
