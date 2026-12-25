# PREDICTIONS-CJSON-X86-WIT-B: cJSON_Minify's x86 theorems at one closed text that the function shortens, " a" (row 1053)

2026-12-24, the 377th vir head, local branch `row1053`. **Written and committed before the build of this module, and before the build of the first witness (bf-1569), which this module imports.** The module is `Brownfield/S2B/X86WitCjB.lean` (340 lines, 44 declarations, sha256 begins `354ef51936c2db85`), written by `tools/mk_cjson_wit_b.py` (481 lines); it has not been elaborated. It is built only after bf-1569 is green, under the next free log number (bf-1570 if the first witness takes one build; then it is build 12 of at most 28).

**The limit of this stage, first.** One text: a space and "a", the bytes 32 and 97, and the NUL; three cells. The SPEC keeps the one byte 97, and its buffer after the run is 97, 0, 0. A green shows that at this one text, in one store, one layout and one machine, the compiled program reaches a done state where the machine's three words at the text are 97, 0 and 0, and that the same three words were 32, 97 and 0 in the machine it started from. So two of the three cells change. It is ONE text: a program that moves every byte one cell down and writes a NUL meets the conclusion here too. It says nothing of a second text, of a comment, of a string, or of any cell other than these three.

## Who wrote the file, and what I did with it
- A read-only agent wrote the tool and the first form of the file from my brief, with no Lean and no git write. I then read the file whole, line by line, against the two built files it takes its forms from and against the first witness.
- **I changed one thing, in the tool, and regenerated.** The four facts that name the layout (`needMainCjB`, `needTblCjB`, `stubCjB`, `retcCjB`) were each closed by the first witness's fact alone. That asks Lean to find one field of two layouts equal, and Lean may compare the two layouts whole first: they differ in their live cells, so that comparison goes through the two stores. Now three of them compare that one field by `decide` and then use the first witness's fact, and the return address's is decided anew. The file's difference from the agent's is those four proofs and one sentence of the header, by `diff`.
- **`startCjB` is the agent's addition, not in my brief; I keep it.** It states the machine's three words at the text before the run. Without it, "the buffer changes" would rest on reading the definition of the memory.

## What was measured before this pin (no Lean ran)
- The tool, run twice into empty folders after the change, wrote the same file, and the file in the tree is that file (one sha256).
- Six mutants of the tool, each one replaced text, each refused and wrote no file: the mirror of the SPEC's `mini` keeping a space (refused at an example of CjsonSpec.lean); the mirror of `region` without its NUL (refused at an example); the text "a" (refused: the kept bytes are not fewer than the text's); a text of two spaces and "a" (refused: the prose names other numbers); a fact's proof that does not use the first witness's fact; a fact's proof that names the first witness's layout.
- The tool's mirror of `mini` and `region` gives the right side of all 16 `example` lines of CjsonSpec.lean (13 with a buffer, 3 with none). None of the 16 is this text: Lean's `decide` on `miniCjB` is the judge of the kept byte, and the stated theorem's proof is the judge of the buffer.
- By the import lines alone, the module and what it imports are 232 modules, the first witness among them; the files that declare the names used unqualified here (`region_toNat`, `SR.regionAt_congr`, the one-region facts of StoreUnion) are among them; X86WitUw and X86WitDn, whose text is spliced, are not.
- `tools/prebuild.py bf-1570` naming the first witness's file and this one: the log's name is free; 0 findings of opened names in the 2 files; no name twice in 563 modules (19 older than their source). Its `generated` check is refused as before this stage, 2 modes not rc 0 (`mk_closed` and `mk_fast`, which wait for the fast form).

## What the file holds (read whole by me, not yet by Lean)
- Three declarations spliced from S2B/X86WitUw.lean into a namespace of their own (`CjB.updW`, `CjB.setW`, `CjB.region_setW`): one cell of a region set.
- The text `sCjB = [32, 97]` and `outCjB = [97]`; `textCjB`; `miniCjB` (the SPEC's answer is `[97]`).
- The store `σCjB`: a zero fill of three cells at 0x0C000000 with the cells 0 and 1 set to 32 and 97; its facts; `regionCjB` (it is the buffer of the text and its NUL).
- The layout `layCjB`: the first witness's numbers, with this store's live cells; `layCjB_ok`, 18 fields.
- The machine `cpuCjB` over `memCjB` (the driver's three words, the two nonzero cells, two argument words); `repCjB`; `startCjB`; `driverCallCjB` at the length word 3.
- The four facts that name the layout, restated of `layCjB`.
- Eight calls, one for each theorem of the chain, with one argument string, which the tool asserts equal to the first witness's under 14 renames.
- `cjson_minify_x86_out_reaches_b_stated`: the last call's statement written out, with the three cells as `[97, 0, 0]`.

| id | prediction |
|---|---|
| V1 | the one target `Brownfield.S2B.X86WitCjB`, after bf-1569 is green: `saltbuild EXIT=0`, 0 error lines |
| V2 | exactly 1 `Built` line, X86WitCjB's |
| V3 | 35 axiom lines of its own, one for each `#print axioms` of the file; each names no axiom, or axioms among `propext`, `Classical.choice`, `Quot.sound` only; none names `sorryAx` |
| V4 | the `#check` line prints `cjson_minify_x86_out_reaches_b` with a type that begins `∃ σ' mm,`: no premise is left |

**Where I am least sure, one declaration each.** A red at any of these is a finding about the route, not about the theorems. The first witness's seven doubts stand under this build too: every form taken from its file is untested until bf-1569.
1. `startCjB`: no built file states a machine's words at the start in this form. It holds only if the store's cell that holds v is the word `BitVec.ofInt 64 v` in the machine. LoaderB.lean's `scaleMem` says so (the word at a byte address is `BitVec.ofInt 64` of the cell's number, 0 where no cell is live), read by me before this pin. What is left is the kernel's evaluation: seven writes, then three reads of 8 bytes, the third at a cell that no write touches.
2. `regionCjB0`: `omega` must find that a cell of a three-cell region at p0Z is one of three addresses, and the kernel must then evaluate two nested `if`s of `updW` and `bufAt` at each. The first witness has the form with two cells and one `if`, unbuilt.
3. `liveCjB_rng`, and the `rep` field of `driverCallCjB0`: `rw [union_empty] at hp` and then `region_inv`. The built one-region file rewrites with its own lemma of its own store and the built two-region file goes through another lemma; neither has this pair.
4. `CjB.region_setW`: its two `simp` calls ran green in X86WitUw, under other imports. `simp` reads every lemma in scope.
5. `needMainCjB`, `needTblCjB`, `stubCjB`: each ends in a `decide` whose statement Lean must first find from the other argument (`Nat.le_trans`, `Eq.trans`). If it does not, the `decide` is asked about an unknown and fails.
6. `repCjB`, `startCjB`, `miniCjB`, `rngCjB` and the fields of `driverCallCjB0` that read the memory: the kernel evaluates lookups in a store built by a fill and two inserts. The built two-region file does this for a store of the same construction.
7. `regionCjB`, `driverCallCjB`, `cjson_minify_x86_out_reaches_b_stated`: accepted only if Lean unfolds `[32, 97].length + 1` to 3, `[32, 97] ++ [0]` to `[32, 97, 0]` and `CJM.region [32, 97] [97]` to `[97, 0, 0]` while it compares the types, the last under the quantifier over i.
8. The eight calls share their premises: a red in one premise is a red in all eight, so V1's error count can be 8 or more from one cause.
9. V2: an import whose compiled file is in date but whose inputs changed is built again; then there are more `Built` lines, and V2 is wrong while V1 may hold.

## What a green would and would not show
- It would show the eight theorems met at a text where the SPEC's buffer after differs from the buffer before, and the compiled program's memory at the done state holding the SPEC's three numbers there, with the start's three numbers a theorem of the same file.
- **One text.** No comment, no string, no escape, no second white-space byte. The tool refuses another text until its prose is rewritten; a text of two spaces and "a" would leave 97, 0, 97, 0, since the SPEC's buffer keeps the old bytes after the NUL.
- One store, one layout. ilen15 is a counting of instruction lengths, not x86's encoding; the bytes of the program are another row's object.
- The out clause reads the CPU's memory in the text's three cells at the done state. Nothing is said of any other cell, and nothing of what the run does between the start and the done state.
- The 0 is declared: the C function returns nothing.
- No red is in this build. A witness with the length word written wrong, and one with the old buffer in the out clause, are owed; at this text the old buffer is not the SPEC's, as at "a" it was.
- The mirror in the tool is Python and proves nothing; it only keeps the file's lists from being typed.
- Read by the author of the brief and of the one change; the file's first form is an agent's.

## Wrong if
The file that the build elaborates has another sha256 than the one above (a change to the first witness's forms after bf-1569 regenerates this file: then this page is amended before the build, and says so); `tools/mk_cjson_wit_b.py`, run into an empty folder at the commit that holds the log, writes a file that differs from the one in the tree; the predictions' commit is not an ancestor of that commit; the log of this module is dated before bf-1569's `EXIT=0`.
