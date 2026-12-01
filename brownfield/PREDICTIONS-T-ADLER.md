# STATUS-vir row 531: T learns adler32_z's three constructs — predictions, pinned BEFORE any change to T

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`, from SURVEY-ADLER (2e88ea1). T is tools/llvm2s1.py
(mechanical, UNTRUSTED). **When this file is committed, T is unchanged from 2e88ea1.** The writer is also the builder. No Lean.

## The change
- **C1, a moving pointer slot.** A promoted ptr slot holds ONE region, as today, plus an int OFFSET carried in the state. A store
  of a gep on the slot's own current pointer (`buf++`, `buf += 16`) moves the offset. A load through the slot's pointer plus k
  reads at (cap, offset + k). A slot that would hold two regions is still refused.
- **C2, a null compare.** `icmp eq ptr p, null` on a region pointer reads false (`ne` reads true). A region pointer is never null in
  T's model. This is T's assumption, and the safety triple's precondition (a capability for the region) carries it.
- **C3, gep `nuw`.** `getelementptr inbounds nuw` is read as `getelementptr inbounds`. T's offset is exact, and the triple bounds it.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TA1 | Three new selftest arms (C1, C2, C3), each RED on T at 2e88ea1 (its fixture REJECTED) and GREEN after. Every existing arm stays green. | `--selftest` on both T's, the arm counts printed | an arm green on the old T, red on the new, or an old arm turning red | blind |
| TA2 | Old T and new T print byte-identical output on every `.ll` already in brownfield/ (object/, probes/), in each mode the tree uses. | a script diffing the two T's outputs per file and mode | any byte differs | blind |
| TA3 | adler32_z.O0.ll is ACCEPTED in `--layer --no-default`. Its `undef_passed` edges are listed and each is read. | T's rc and message | rc 3 | blind |
| TA4 | A differential: T's term under the reference S1 interpreter agrees with native adler32_z (the same C, clang -O0) on 400 random inputs, at least 20 of them with len ≥ NMAX. A C1 MUTANT (a store of a gep does not move the offset) differs on at least 100 of the 400. | a new tools/diff/run_diff_adler.py | fewer than 400 agree; the mutant differs on fewer than 100 | blind |

**What would show this file wrong:** a row edited after T is changed.
