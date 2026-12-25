# RESULTS-CJSON-X86-X12: on their premises, compiled cJSON_Minify returns the declared 0 and leaves the SPEC's buffer in json's cells, where a source run returns and the machine does not run out of room; one build (row 1053)

2026-12-24, the 374th vir head, local branch `row1053`. Predictions pinned at b1c05a1d (PREDICTIONS-CJSON-X86-X12) before the build. **Build 7 of at most 28: bf-1565, `saltbuild EXIT=0`.**
*Note of 2026-12-24, after a read by two non-authors and before this branch was published: on this page "compiled cJSON_Minify" is the code that VIR compiles from T's hardened term of the function in cJSON v1.7.10 (pointer-move checks added, the result declared 0), in the layer's x86 model: not a C compiler's output, not bytes, no run on hardware; the step from the C to the term is not a theorem.*
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**What is proved,** each for T's hardened term of cJSON_Minify v1.7.10 at its typed instance, **on these premises:** every byte of the text s is 1 to 255; the SPEC has an answer `out` for s; json's region has |s| + 1 cells that hold s and its NUL; the store is well formed, placed, and every cell of it holds a number in range; a layout; a machine at the driver's call.
- `cj_noFaultPV`: no run of the typed instance faults, and each that returns, returns a value. From the safety half of L2's claim.
- `cjson_minify_x86_value`: every source run that returns is matched, at some number of x86 steps, by compiled code that ends `done` with words related to the declared 0, **or by a resource exit**.
- `cjson_minify_x86_out`: the same, and at the done state, for every i below |s| + 1, the machine's 8-byte word at json's cell i is the i-th number of the SPEC's buffer (`region s out`: out, a NUL, and behind it what the text had there).
- `cj_bufAt_cell`: a small lemma, the buffer's cell i as the list's i-th number.

**What it does not say:**
- **That a run returns, or that the compiled code reaches its answer.** Both theorems speak of a source run that returns, and both leave the resource exit open. The total form is a later stage.
- **That the premises can be met together.** No closed store is shown. Until the witness, each theorem could be about nothing. **Since builds 11 and 12 (bf-1569, bf-1570) there are two:** RESULTS-CJSON-X86-WIT-A and RESULTS-CJSON-X86-WIT-B.
- **That a wrong statement would have failed.** The three mutants (the old contents, the value 1, one cell more) are the next build. Today the page has green only.
- Anything of a cell that is not json's; anything measured on a machine (the x86 model is the layer's own).

## Scores
| id | prediction | result |
|---|---|---|
| X1 | `saltbuild EXIT=0`, 0 error lines in either order, a `Built` line for each of the two modules | **HOLDS.** EXIT=0; 0 tagged error lines by the two-order pattern and 0 lines with the word in any case; `Built Brownfield.S2B.X86Cj` and `Built Brownfield.S2B.X86OutCj` |
| X2 | 4 own `#print axioms` lines (2 and 2), none outside the three, no `sorryAx` | **HOLDS.** 2 and 2. Three of them name `propext`, `Classical.choice`, `Quot.sound`; `cj_bufAt_cell` names `propext` and `Quot.sound` alone. The log has no `sorry` in any case |
| X3 | the `#stmt_id` line reads `IDENTICAL`, the allowance fired 1 time | **HOLDS**, to the letter |
| X4 | each `Built` line under 60 s | **HOLDS.** 6.3 s and 1.2 s |
| X5 | no third module is built | **HOLDS.** 2 `Built` lines and 154 `Replayed` lines in 994 jobs. The ten modules with an .olean older than its source were not built again |
| X6 | no `sorry`, `set_option`, `maxHeartbeats` or `maxRecDepth`; each file byte-equal to the tool's output | **HOLDS.** 0 of each word in the two files; both were compared (`cmp`) with a run of the tool into an empty folder before the predictions' commit and are unchanged since |

None of the five places where I would have looked first was a fault. The footprint guard beside the build read two processes, peaks 0.26 GB and 0.23 GB, none stopped (its output for this build is not in the repository). The log has no warning that names either file.

## What the green shows and what it does not
- The proof text of the two templates stood with the listed edits: the safety half of `cj_claim` has the form that `s1_nostick` wants; `omega` gives the bound at the computed length; the cell from `regionAt_cell` is rewritten by `cj_bufAt_cell` at the first try.
- The table's entry for json is derived from the region inside both proofs. So the two theorems have one premise fewer than their templates, and `cj_value_typed`'s |s| + 1 and the compiler's `Ln` are joined: the S12 page's open sentence on that is closed here.
- **`#stmt_id` compares the last five binders and the body with G's.** It says nothing of the premises before them, and the out theorem has no such line (its template has none).
- **A green build does not show that the cell clause is the right one.** The clause is written in list form by this stage's author and read by nobody else yet. For i below |s| + 1 the `getD` takes no default by `CJM.region_length`, which this file does not use.

## Generators
`tools/prebuild.py`'s `generated` reads 3 of 56 modes not rc 0 on this branch (`mk_closed`: no closed call; `mk_total` and `mk_fast`: no row for this program in the rooms' table), as the predictions page says. They are the later stages' and stand until those stages.

**Stage X1/X2 has taken 1 build of its 2 to 5.** Row 1053 stands at 7 of at most 28. Next: the reds of this stage in one file and one build; then the total form, with room.

## Wrong if
bf-1565's log in this commit is not the build's own; a `Built` line in it names a third module; `git diff b1c05a1d -- Brownfield/S2B/X86Cj.lean Brownfield/S2B/X86OutCj.lean tools/mk_cjson_x12.py` at this commit is not empty.
