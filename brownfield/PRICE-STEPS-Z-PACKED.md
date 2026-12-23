# PRICE-STEPS-Z-PACKED — a step bound for sudo's unescape loop in the bytes it reads, not the buffer's length (STATUS-vir row 1034)

Written 2026-12-21 by the 312th vir head. A price page and one model run; no checker, claims or instance line is written. Row 1017 bounds the
loop by 22,121 + 19,187 Lf, where Lf is the length of the buffer `from`. The loop reads k strings packed back to back and stops at the last
one's NUL. The bound wanted is in Z = (the last NUL's index) + 1. Row 1032 (WHYNOT-STEPS-UNESC-Z.md) shows that StepsCheckZK cannot give
it: its assumption names ONE zero cell, and the edge 16 -> 1 steps past a NUL to the next string.

**In one line.** Change what a label assumes, from "the cell at index + Z - 1 is 0" to a COUNT: at least x of the next Z cells are 0, and the
first nz of them are known not to be. In the model every path of the loop is then accepted, at row 1017's own rate, 19,187 a cell.

## The rule (route B, recommended)
ZN(x, Z, nz) at a label: of the src cells index .. index + Z - 1, all in the capability, at least x are 0, and the first nz are not 0. x is
the claim's measured word (here word 4, the strings left). So Z ≥ nz + x.
- **A step past a NUL costs nothing to justify.** Index + 1 with x less 1: dropping one cell drops at most one zero.
- **A step past a byte of a string** keeps x, so it must know that the cell it drops is not 0. That is what nz carries. The loop's own tests
  give it: label 3 reads `from[0] != 0`, label 5 reads `from[1] != 0`.
- **A store** must not touch the counted cells. ZP asked that of one cell; ZN asks it of all Z. The start has it: the two regions are disjoint.

## The model run (probes/steps2/unesc_zn_walk.py, its output unesc_zn_walk.out; 1 s)
It walks the 44 paths of labels 0 to 18 in logs/bf-1270.log. No Lean is run, and the model is its author's reading of a checker that does not
exist yet.

| read | value |
|---|---|
| refused paths | none |
| nz, derived from the calls | 0 at labels 1, 2, 3, 13, 15, 16; 1 at 4, 5, 10, 12; 2 at 6, 7, 8, 9 |
| least rate with a fixpoint | 19,187 (at 19,186 there is none) |
| the bound it would give | 19,268 + 19,187 Z |

The rate is row 1017's. The constant is below row 1017's 22,121; why was not looked into, and the page claims nothing from it.

**Controls**, each one rule or one word changed, each refused at the label named: no memory of a nonzero cell (labels 9 and 12); 16 -> 1 without
x less 1 (16); 12 -> 3 with the index plus 2 (12); label 5's zero test with its outcomes exchanged (12). The last was typed as 9 before the first
run and was wrong: the step 9 -> 10 still has one known cell to leave, and it is the next step that lacks one. The expectation was corrected after
the run, with the reason in the file, so that control shows the rule refusing and is not a prediction that held.

## The other two routes
- **C: no new checker.** Take row 1017's theorem at Lf = Z, then show that a run which never faults with the shorter length word goes the same way
  with the longer one. The length is an ordinary word to the compiled code, so this needs a relation between two runs and a check that the word is
  only ever compared with an index. No lemma of that kind exists in the tree (searched by name: mono, frame, agree, congr). Its gain would be
  larger, since it would turn every bound in a capability's length into one in what is read. Worth its own page if a third program wants it.
- **A: stop the checker at label 1**, bound one string's pass, and add the passes up over the strings outside it. It needs a checker that treats one
  label's bound as given, the fact that Z is exactly 1 at label 16 (ZP says the cell is 0, not that it is the first), and an induction over the
  strings. That is more proof than B, for the same bound.

## The price of route B, by the last checker
StepsCheckZK (1,630 lines) went from its baseline to its start rule in 16 logs, bf-1312 to bf-1327, for a copy and three rule changes. B is a copy
of it and four changes: (1) ZN in ZP's place, with its store and step lemmas; (2) nz carried along a path, beside the box; (3) the test and call
rules; (4) the start, from `Seg` (row 1017's premise) and the disjoint regions. Then one instance, as row 1017's (3 builds).
**Estimate: 14 to 24 builds.** The first risk is (2): chkZ and chkLetZ pass the box along every arm, and nz must go beside it in both soundness proofs.
The second is (1)'s step lemma, a count over a range of cells after its first cells are dropped.

**Stop rule.** If (1) and (2) are not green in 10 builds, stop and write why. This is P3: it makes a proved bound tighter and finds no fault.

## Wrong if
A path of bf-1270 that the model accepts cannot be justified by the four rules as stated above, or the loop has a step past a byte that no test
on the same pass has shown to be nonzero.
