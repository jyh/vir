# STATUS-vir row 527: `land` for EVERY int32 a and b, by a structural size method — predictions, pinned BEFORE the probe

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`. Row 524 (RESULTS-TARGET-LAND) found that land's
arithmetic does not close by `rfl` at free a and b: the 913-element size list and the table's needs timed out even at 10x
bounded heartbeats. evidence's READ-524 split the causes: the closed-sum `decide` scales, and the wall is at the free
variables. This row does NOT try a third `rfl` over the 913-element list. **When this file is committed, none of the files
below exists.** The writer is also the builder.

## Why a structural route should work here (read from the source, before any build)
- In `tl_land_nd a b` (Brownfield/TL_land_nd.lean, generated), a and b occur exactly twice: as `.const (.int a)` and
  `.const (.int b)` in main's two `ofInt` letOps. The dispatcher body `tl_land_nd_body` mentions neither.
- `lower2A` of an int constant returns the table unchanged (compiler/VIRC/Lower2.lean). The table is written only at the
  `fix` atom, from the closed body. So the table is the same term at every a and b, and the table body holds most of the
  913 instructions.
- `S3.bytes_append`, `S3.bytes_gen` and `S3.bytes_flatMap` split `bytes C (allCode C tbl main)` into the entry stub, the three
  exit codes, `gsz C main` and one `gsz` per table body. `S3.gsz_congr` and `S3.bytes_ilen` say a size depends on the context
  only through ilen, the fix flags, the table length and chk. With the table fixed, all four are the same at every a and b.
- So the only open arithmetic is main's own code: two `mop`s and the call. Everything else is a closed term for `decide`.

## The objects
- `attempts/LandAllProbe.lean` (an audit build; `pp.deepTerms true`). At C0 := the context at a = b = 0, it reduces:
  - main's code sizes `(S3.gen C0 0 main).map (S3.AI.size C0)` at FREE a and b, and their sum;
  - at a = b = 0: the four fixed pieces' bytes, and the sum of `gsz C0` over the table.
- `Brownfield/X86Size.lean` (library, GENERIC, no program named):
  - `bytes_entryStub` (the stub's size does not depend on main's address);
  - `bytes_allCode`: for every C, tbl and main, the whole code's bytes = the four fixed pieces + `gsz C main` + the sum of
    `gsz` over the table;
  - `hcanon_base0`: for every lower3u program at base0, hcanon from a byte bound (evidence's READ-524 NOTE: hcanon_l was
    hcanon_u copied).
- `Brownfield/X86LandAll.lean` (library):
  - land's C and P at (a, b);
  - `tbl_l`: the table at (a, b) equals the table at (0, 0), by `simp only` over the lowering's equations;
  - the context facts (ilen, fix, tblLen and chk equal at (a, b) and (0, 0));
  - `sizesMain_l`: main's size list by `rfl` at free a and b, WRITTEN BY A SCRIPT from the probe's log;
  - `bytes_l`: 13,280 by the structure above, with the closed rest by `decide`;
  - `needTbl_l`, by `tbl_l` and then a closed `decide`;
  - `land_x86_concrete (a b)` and `land_x86_run (a b)` at `cpuU`.
- `attempts/LandAllMut.lean`, the RED, built before the library file: `bytes_l` stated as 13,279.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| LA1 | At free a and b, main's size list prints as numerals in {1, 5, 6, 15}, with at most 100 entries. The fixed pieces, main's sum and the table's sum add to 13,280, LD1's sum read from bf-078's log. | the probe's log, the sums compared by a script | a term that mentions a or b, more than 100 entries, or a different total | blind |
| LA2 | `tbl_l` closes by `simp only` over the equations of `eL`, `tl_land_nd`, `tyT`/`tyA`/`tyL` and `lower2T`/`lower2A`/`lower2L`/`opCode`, at the default limits. No `rfl` or `decide` evaluates the table at free a and b. | the bf log | it needs raised limits, any other method, or does not close | blind |
| LA3 | `bytes_allCode` and `hcanon_base0` close for every C, tbl and main from S3's lemmas, with no program named. Axioms are at most propext, Classical.choice and Quot.sound. | the bf log, `#print axioms` | an error, a program-specific premise, or another axiom | blind |
| LA4 | `bytes_l` closes at free a and b by that structure. The only `rfl` at free variables is main's list (at most 100 entries); the closed rest is one `decide`. Raised limits appear, if at all, only on that closed `decide` (maxRecDepth, as bytes5's). `needTbl_l` closes by `tbl_l` and a closed `decide`. | the bf log | any other fact needing raised limits, or a `rfl` over more than main's list | blind |
| LA5 | `land_x86_concrete` prints the four int32 bounds, `DriverCall layU [] m s`, `s.rip = base0`, the run and `Atom.eval` as its explicit hypotheses. `land_x86_run` prints only the four bounds, the run and `Atom.eval`. Both use the standard three axioms at most. No lemma of rows 521, 524 or 526 changes. | the bf log; the git diff of the row | another hypothesis or axiom; an edit to X86Concrete, X86Witness, X86Land11 or X86Live | blind |
| LA6 | The red comes first: the mutant has exactly 1 error, at `bytes_l`'s closed `decide` (13,279 is decided false). Its other facts are green. | the mutant's bf log | 0 errors, or more than 1 | blind |
| LA7 | 4 builds in all (the probe, the mutant, the library at most twice). | `saltbuild EXIT=` lines | more than 4 | blind |

**What it tests:** whether a program's target-side arithmetic at free inputs costs its OPEN part only (here two `mop`s and a
call) plus closed `decide`s, rather than a defeq over all of its code. If LA2 and LA4 hold, the cost of every-a-b no longer
grows with the table body.

**What would show this file wrong:** a row edited after the probe is committed.
