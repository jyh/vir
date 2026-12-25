# PREDICTIONS-CJSON-X86-X12: cJSON_Minify's value and its buffer at x86, two derived files in one build (row 1053)

2026-12-24, the 374th vir head, local branch `row1053`. **Written and committed before build 7 of at most 28 (bf-1565).** No Lean has run on these two files.

## What is built
`tools/mk_cjson_x12.py` writes two modules. It elaborates nothing; what it renames and edits it prints, and it refuses a name of either template that is left in a derived part.

| module | from | what it states |
|---|---|---|
| S2B/X86Cj | the hardened c-ares count's S2B/X86Kj (header replaced, ordered renames, eight edits, two regions written new, the length word twice) | `cj_noFaultPV`: no fault at the typed instance, from the safety half of L2's claim. `cjson_minify_x86_value`: **on its premises**, a source run that returns is matched by compiled code that ends `done` with the declared 0, or by a resource exit |
| S2B/X86OutCj | X86Cj's own value statement, with one clause more, and the proof text of the plain count's out theorem (S2B/X86KvOut, the one out theorem of the layer with a single region) | `cj_bufAt_cell`: a buffer's cell i as the list's i-th number. `cjson_minify_x86_out`: the same, **and at the done state each of json's \|s\| + 1 cells holds the number that the SPEC's buffer has there** |

**The premises of both theorems:** every byte of the text s is 1 to 255; the SPEC has an answer for s (`minify s = some out`); json's region has |s| + 1 cells that hold s and its NUL; the store is well formed, placed, and holds numbers in range; a layout; a machine at the driver's call. Both are about a source run that returns.

**Four places where cJSON is not the count, each an edit of the tool:**
1. Its L2 statement is `CJV.cj_claim` over a closed text: `s out hT hm` stand where the count has six premises.
2. The region's length is the computed `s.length + 1`, where the count has a variable. The driver's second word is `BitVec.ofNat 64 (s.length + 1)`.
3. **The table's entry for json is derived inside the proof** (`hjR`, by `STU.region_lookup` and `STU.lookupR_left`), where the count takes it as the premise `hnR`. The theorem has one premise fewer than its template, and a later witness one obligation fewer.
4. The done line has the transfer theorem's own text of the value, `BitVec.ofNat Width.w32.n 0`, because the proof rewrites by that equation. The 0 is DECLARED: the C function returns nothing.

**Three choices in the out theorem:**
- The cell clause is in LIST form: cell i holds `Int.ofNat ((CJM.region s out).getD i 0)`. `bufAt` goes through `(a - p).toNat`, which a reader would have to undo; `cj_bufAt_cell` undoes it once, and one `rw` line in the proof uses it. For i below |s| + 1 the `getD` never takes its default (`CJM.region_length`); that is not stated in this file.
- `regionAt_cell` is imported from S2B/X86KvOut, where it is declared. It is not declared twice and not moved.
- `hcl` (every cell of the whole store holds a number in range) stays a premise: it speaks of the frame too.

## Predictions
| id | prediction |
|---|---|
| X1 | bf-1565, targets `Brownfield.S2B.X86Cj` and `Brownfield.S2B.X86OutCj`: `saltbuild EXIT=0`, 0 error lines in either order, a `Built` line for each of the two modules |
| X2 | the two files' own `#print axioms` lines are 4 (2 and 2); none names an axiom outside `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` |
| X3 | X86Cj's `#stmt_id` line reads `IDENTICAL`, the allowance fired 1 time: the value theorem's last five binders and its body are G's (`S3.B.G.compile_x86_noovf`) at this program's arguments, but for the value |
| X4 | each of the two `Built` lines is under 60 s (the templates: 2.6 s in bf-500, 8.7 s and 9.1 s for the out file) |
| X5 | no third module is built: every other line of the build is `Replayed`. Before the pin, 10 of the 177 other modules of this project under the two files' imports had an .olean older than its source; 8 of them are this row's own files, which two rebases of this morning wrote again byte for byte (no `.lean` file differs between the branch before and after; 2 other files do), and 2 have stood so since 12-04 |
| X6 | neither file has a `sorry`, a `set_option`, a `maxHeartbeats` or a `maxRecDepth`; each is byte-equal to what the tool writes into an empty folder |

**Where I would look first if X1 is false, in this order:** (1) `cj_noFaultPV`'s first line: the safety half of `cj_claim`, which the transfer proof throws away and no proof has used at this instance. `CjClaim` is a `def`; its `Triple` is the count's, so the form should be the one that `s1_nostick` wants. (2) the bound `s.length + 1 ≤ 2 ^ 60` by `omega` from `hpl` at a computed length. (3) `rw [cj_bufAt_cell] at hHq`: whether the cell that `regionAt_cell` gives has the form `CJV.bufAt json l (json + ↑i)` to the letter. (4) the last `exact` of the out proof: `Int.ofNat` on one side and a cast on the other. (5) the count's proof text binds a local `hm` at one `obtain` of `cj_noFaultPV`; here `hm` is also a premise, used before that line, so the new one shadows it.

## What this stage does not say, whatever the build says
- **That a run returns, or that the compiled code reaches its answer.** Both theorems are about a source run that returns, and each leaves the resource exit open. The total form (`_total`, `_reaches`, with room in the environment and on the stack) is the stage after this.
- **That the premises can be met together.** No closed store is shown here. Until the witness, each theorem could be about nothing.
- **Anything of a cell that is not json's:** the stack, the environment, the frame.
- **That the mutants are refused.** The reds are a second build, owed next: the out clause with the OLD contents (`s ++ [0]`), the value 1, and the clause for `i < s.length + 2`. A red there shows that this proof text does not prove the mutant, not that the mutant is false; a closed text that tells them apart is the witness's stage.
- **Nothing here is measured on a machine.** The x86 model is the layer's own.

## Before the build: tools/prebuild.py refuses, and the build is fired all the same
`log` (bf-1565 is free), `names` (0 findings in the 2 files) and `twice` (no name twice in 480 modules) are good. `generated` is REFUSED: 3 of its 56 modes are not rc 0, measured with the two files in the tree: `mk_closed` (`cjson_minify_x86_value: no closed call`: the witness), `mk_total` and `mk_fast` (`KeyError: 'Cj'`: the rooms' table has no row for this program). All three are about LATER stages. The other 53 modes and the 3 diffs read rc 0. After the S12 stage it was 5 of 56; `mk_fn` and `mk_fn_closed` now read rc 0. A fourth would be news.

## Wrong if
A line of the two files was edited by hand after the tool wrote them; the predictions' commit is not an ancestor of the commit that holds bf-1565's log; a `Built` line of bf-1565 names a module that is not one of the two and the results page does not say so.
