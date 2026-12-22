# PREDICTIONS-PRICE-CJSON-X86: what the x86 half of cJSON_Minify v1.7.10 would cost, measured on this program (row 1051)

Written 2026-12-21 by the 317th vir head, on local branch `brownfield-cjson`, before the measurements below. **No Lean is run for this row.** The rule's range is 29 to 82 builds (PRICE-CJSON, Addendum 1), and it has never been
measured on this program. The price goes to PRICE-CJSON as Addendum 5, and then it is a question; the default is that x86 is not started.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**Read before this page was written,** so no prediction below is about it: the five x86 stages' builds of the four templates (musl v1.1.2 32, musl's agent-written fix 27, sudo's twin 37, the c-ares whole 82; RESULTS-CHAIN-LOGS-918), the
source of three files of musl's agent-written fix (SrcDnM2, SrcDnM2T, X86DnM2), and the three L2 files of cJSON.

## What is measured, and how
1. **Stage 3** (every number that the run computes fits its machine word) is the dearest stage and the widest (6 to 40). Its proofs walk the blocks as L2's do, with another stepper. A script reads the 49 blocks' jumps from the
   term and asks of each cycle whether an index moves on it; a second one lists the tactics of L2's block lemmas and looks for the stage-3 rule that answers to each.
2. **The witness** (12 to 26 by the templates) was built by hand for each program. Rows 991 to 998 made its parts generic. The builds that a program's closed call has cost since then are counted from the logs.
3. **The rest** (typing, statics, transfer, the two theorems) by the generators that exist: which of them take a program with one capability, no Int parameter and one region.

## Predictions
| id | prediction |
|---|---|
| CX1 | There is a cycle of blocks on which no index moves, and every such cycle passes the exit of the `//` comment at its newline (block 19). So stage 3 cannot be proved here as it was for musl's fix, where each block's lemma speaks of every store with the same regions: the cells have to be known, as they are at L2. |
| CX2 | Every tactic of L2's block lemmas has a stage-3 counterpart in the tree, but for at most one, the store into a lone region. |
| CX3 | Of the programs that got a closed call after row 991, none needed more than 4 builds for it, reds included. |
| CX4 | No generator of the S12 stage takes this program without an edit: each has the names or the two regions of its own program in it. |
| CX5 | The new range is at most 30 at its top and at least 10 at its bottom. |

## What would show it wrong
A stage that none of the three measurements sees. The first build that could prove the price wrong is named in the addendum, and it comes first if the answer is yes.

*Scored the same day in PRICE-CJSON.md, Addendum 5: CX1, CX4, CX5 HOLD; CX2 and CX3 are FALSE.* *[row 1055: CX1's cycle holds; that the cells have to be known does not follow from it, and is false.]*
