# RESULTS-CJSON-X86-WIT-A: at the closed text "a", where cJSON_Minify has nothing to remove, the premises of the eight x86 theorems are met together; green at the first build; this does not show the compiled function changing a byte (row 1053)

2026-12-24, the 381st vir head, local branch `row1053`. Predictions pinned at 33c6b82c (PREDICTIONS-CJSON-X86-WIT-A) before the build. **Build 11 of at most 28: bf-1569, `saltbuild EXIT=0`.** The file that was built has the pinned sha256 (it begins `8de7250cf4fa8780`), read before the build.
*Note of 2026-12-24, after a read by two non-authors and before this branch was published: on this page "cJSON_Minify" and "the compiled function" are T's hardened term of the function in cJSON v1.7.10 (pointer-move checks added, the result declared 0) as VIR compiles it, in the layer's x86 model: not a C compiler's output, not bytes, no run on hardware; the step from the C to the term is not a theorem. Of the eight theorems that the title calls "x86 theorems", six are about the x86 model; `cj_noFaultPV` and `cj_typed_halts` are about the source run.*

**The limit of this stage, first.** The text "a" has no white space and no comment, so the SPEC's answer is the text itself and the buffer after the run is the buffer before it. A program that returns 0 and leaves the buffer alone meets the conclusion at this text too. The text that the function shortens is the next stage (PREDICTIONS-CJSON-X86-WIT-B) and is not in this build.

| id | verdict | measured |
|---|---|---|
| W1 | **HOLDS** | `EXIT=0`, `saltbuild COUNTS err=0`; 0 error lines by the two-order pattern and 0 lines with the word `error` in the log's 4,179 lines |
| W2 | **HOLDS** | 1 `Built` line: `Brownfield.S2B.X86WitCj` (6.4 s), job 1017 of 1017 |
| W3 | **HOLDS** | 20 axiom lines from X86WitCj.lean (its lines 140 to 159): `textCjA` and `miniCjA` on no axiom; `boundCj_lt` on `[propext]`; `hbytesCj` on `[propext, Quot.sound]`; the other 16 on `[propext, Classical.choice, Quot.sound]`. The log has 0 lines with `sorryAx`. It has 634 axiom lines in all: the other 614 are replayed from imports and were not predicted |
| W4 | **HOLDS in what it says, not in its letters** | the `#check` line prints `cjson_minify_x86_out_reaches_a` with a type that begins `∃ σ' mm ws m',` and has no arrow before it: no premise is left. The pin quoted the beginning as `∃ σ' mm,`; Lean prints the four bound names of the two nested quantifiers in one list |

## The seven doubts
None came about.
1. `needMainCj` and `needTblCj` are accepted: at this code the two needs are at most 64, layZ's buffer. The needs themselves are still not measured as numbers.
2. `stubCj` is accepted by `decide +kernel`: layZ's stub address holds for cJSON's program.
3. `boundCj_lt`: the whole file was elaborated and checked inside the 6.4 s of its `Built` line.
4. `regionCjA0` and 5. `regionCjA`, `driverCallCjA` are accepted.
6. `cjson_minify_x86_out_reaches_a_stated` is accepted with the two cells written as `[97, 0]` and the bound as `i < 2`: its proof is the name of the unstated call alone, so Lean unfolded the SPEC's region at "a" to that list while it compared the two types.
7. No import was built again.

The build's one lean process peaked at 0.71 GB of physical footprint (`tools/footprint_guard_all.py`, limit 40 GB: watched 1 process, stopped 0, 24 rounds; the guard's output for this build is not in the repository).

## Not predicted
- **8 warnings of Lean's linter, one for each of the eight calls:** "Definition … is a proposition; use `theorem` instead of `def`" (X86WitCj.lean lines 90 to 121). The tool writes each call as a `def` with no stated type, so that its type is whatever the applied theorem gives. The kernel checks a `def` as it checks a theorem; the difference is that a `def` can be unfolded by later files. One file imports this module, the second witness's (S2B/X86WitCjB.lean, not built yet); it names none of the eight. The log has 472 warnings in all, the others replayed from imports.

## What is shown
- **None of the eight theorems of cJSON's x86 chain is about nothing.** One closed text ("a"), the count's store σZ with the empty frame, the layout layZ, the program at ilen15 and base0, and the machine cpuZ meet every premise of each of them at once, the two premises of room included.
- `cjson_minify_x86_out_reaches_a_stated`, with no hypothesis: there are a source store σ' and a number of steps mm at which the x86 state is R3-related to a done word state, with words VRel-related to the declared 0, and the CPU's two 8-byte words at the buffer read 97 and 0.

## Limits
- **The function is not shown to do its work** (the bold paragraph above). The red of bf-1566 that keeps the old buffer in the out clause states a true sentence at this text.
- One text, one store, one layout, one machine. Nothing bounds the number of steps; mm and σ' are under `∃`.
- ilen15 counts every instruction as 15 bytes. It is not x86's encoding; the bytes of the program are another row's object.
- The out clause reads the CPU's memory in json's two cells at the done state and says nothing of any other cell. That the machine's memory held 97 and 0 there at the start is the definition of the count's memZ, not a clause of a theorem here.
- The 0 is declared: the C function returns nothing.
- **This stage has no red.** The count's red for a witness, the length word written wrong, has no twin here yet.
- `check_generated` still reads 2 modes not rc 0 on this branch (`mk_closed`: ClosedCj.lean is not written; `mk_fast`: FastCj.lean and FastCheckA.lean differ), read again before this build by `tools/prebuild.py bf-1569`, which refused on that check alone (a tool's output; it is not in the repository).
- That the 21 other imports were current was a reading of dates before the pin; W2's one `Built` line agrees with it.
- Read by its author alone.
