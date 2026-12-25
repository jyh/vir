# PREDICTIONS-CARES-COUNT-OUT: the compiled count of c-ares 1.11.0 leaves the name's cells as it found them, on the machine (row 1133)

Pinned 2026-12-22 by the 351st vir head, before the first build of the new Lean file and before the first run of its red. The count is the first pass of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**NOTHING HERE WAS ELABORATED BEFORE THE PIN.** `Brownfield/S2B/X86KvOut.lean` and `attempts/X86KvOutMut.lean` are written by `tools/mk_x86_out_one.py`; no line of either has been seen by Lean. A first build that is red by a slip of proof text is no falsifier. A STATEMENT that has to change is one, and so is a build count over the price.

**The question.** Row 1127's price (a page written by another model than this author's, on a branch of its own that is not yet in this tree) is for one sentence about one machine: the compiled count runs, then the compiled name writer runs in a buffer of the counted size. Its way A needs, of the count's run, the answer AND the name's cells as they were, since the writer reads them next. `cares_count_x86_value_reaches` (`S2B/TotalKv.lean`) says so of itself: "nothing is said of memory". Row 1132 (my read of the price) said that the frame is already at the source: `kv_value_typed` (`S2B/TransferKv.lean`) ends with the name's region as it was, and G_mem (`compile_x86_mem`, `S2B/ComposeMemT.lean`) carries a final store's cells to the machine. This row is the first test of way A: is that so, in one build.

**Asked before this pin, so a record and no prediction (CO1).**
- `tools/mk_x86_out_gen.py`, the generator of the writers' `_out` twins, was READ, not run: its lines 56 to 60 assert a post region with its function in parentheses and a pre of two regions joined by `∗`; the count's Transfer theorem has one region and a bare `fn`.
- `python3 -I -B tools/mk_x86_out_one.py . <scratch>/X86KvOut.lean <scratch>/X86KvOutMut.lean` (a dry run outside the tree): 16 edits (13 for the module, 3 for the red), each at an anchor that occurs once; the binders of the three twins are the sources' (1,518, 1,419 and 1,532 characters); the module has 143 lines; the red's read-back line is 54, `hHq` at column 55. The run into the tree gave the same two files but for one line of a docstring, mended between the two runs (`fn i` for `fn (name + i)`).
- `tools/open_census.py --dry` on the two dry outputs: 0 findings.
- bf-787 (`attempts/X86OutUjMutF.lean`, the red of a writer's twin by the older generator): one error, "Application type mismatch" at the argument `hHq` of `readback_cell`. CO4's wording is taken from it.

| id | prediction |
|---|---|
| CO2 | `Brownfield/S2B/X86KvOut.lean` has four theorems. `regionAt_cell`: a region inside a union with a frame has its entry and its cell b + i. `cares_count_x86_out`, `cares_count_x86_out_total`, `cares_count_x86_out_reaches`: the binders of `cares_count_x86_value`, `_total` and `_reaches`, unchanged, and in the done branch one more conjunct: for every i < Ln, the machine's 8-byte word at `cellAddr (scaleLay name) i` is `BitVec.ofInt 64 (fn (name + i))`. |
| CO3 | Green in at most two builds, its four own `#print axioms` lines on propext, Classical.choice and Quot.sound at most, no heartbeat limit named, no `sorry`, no new lemma about word code (`readOnly_mem` is not used). |
| CO4 | The red, `attempts/X86KvOutMut.lean` (the value twin with each cell claimed as its number plus one): `saltbuild EXIT=1`, ONE error, at line 54, column 55, "Application type mismatch" at the argument `hHq`; no timeout. The line, the column and the count are the prediction; the wording is the less sure part. |
| CO5 | No Lean file that was there is edited; `tools/mk_x86_out_gen.py` is not edited. |

**Price:** 1 to 2 Lean runs for the green, the red one more; a stop at 4. Under the hold on large writes: one run at a time under the build lock, started only with 20 GiB or more free, stopped under 15.
**What would show it wrong:** G_mem's done branch not giving the cell with `kv_value_typed`'s store half and `readback_cell` (then the frame needs a lemma about word code after all, and way A's step (1) costs more than row 1132 said); a statement of CO2 that has to change; the mutant green; an axiom beyond the three; a long rebuild of an import.
**What it will not say:**
- That the count's run and the writer's run are on one machine. This is step (1)'s first half; the count at the addresses of `s4/`, the caller's moves and the two passes together are later rows.
- Anything of a cell that is not the name's: the stack, the environment, the control block. The count writes there.
- That the premises can be met on a machine. They are those of `_reaches`, character for character (the generator asserts it), and `S2B/ClosedKv.lean` meets those at closed arguments; no closed call is made with the new theorem.
- Anything new of the value: the first conjunct is `cares_count_x86_value`'s.
- That the mutant's sentence is false for every name: the red shows that THIS proof does not give it. (With the green twin it is false whenever Ln > 0 and the count returns, since a 64-bit word is not itself plus one; that is said here and not proved.)
