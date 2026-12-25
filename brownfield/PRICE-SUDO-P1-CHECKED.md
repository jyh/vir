# PRICE-SUDO-P1-CHECKED: a theorem for the fourth program, the old loop of sudo 1.9.5p1 WITH the compiler's bounds checks (row 1077)

Written 2026-12-22 by the 326th vir head, on local branch `brownfield-p1dom`. No Lean was run. A price, not a result: nothing below is proved unless a file is named for it.

`s4/` ran four programs. Three have a theorem from raw cells to raw cells (`p1_ran`, `p2_ran`, `p2j_ran`). The fourth is `origchk`: the term of the loop that had CVE-2021-3156, lowered by `lower3`, which puts an index check at every load and store. On 1,003 inputs it stopped with FAULT on the 441 where the C leaves its memory, and nothing outside of the buffer had changed (SD6). The page of the runs says of it: nothing proved here.

## What could be said
For ANY bytes in `from`, any `size` and any k that is not 0 as a word, at `s4/`'s addresses, the machine comes back to its caller, and either
1. the status is 0, the answer is `user_args`, and the cells are those that `p1_ran` gives, where one pass over `from` has a text that fits; or
2. the status is 1, FAULT, where it has none or it does not fit;

and in both cases `from` is as it was, and so is every cell of any other region that the caller holds, the cells right before and right behind `user_args` among them.

That is the overflow of the CVE stopped by the compiler, as a theorem and with no premise on the input. It is not the bug mended: in case 1 the text can still be the wrong one (`p1_ran_closed`), and in case 2 nothing would be said of what is in `user_args`.

## What is there
| needed | there | where |
|---|---|---|
| a general theorem with the FAULT end | yes | `S3.B.compile_x86`, clause (2): a source run that faults ends at the machine in FAULT, in OVF or out of room (`Brownfield/S3T/Cross3.lean`). Applied once in this folder, to `sum_copy` on a closed call, by its first clause, the runs that return (`S2B/X86WitSfG.lean`); never by its second |
| that each input is one or the other | yes | `p1u_runs` and `p1u_fault_run` over the compiled term, for any store (`Brownfield/SudoP1ExactUp.lean`) |
| that the compiled term faults where that term does | a link is missing | the two are `eUp'` and a typed twin of it, `eTyUp`, that the compiler takes. Runs that return cross from one to the other (`s1_refines`, `s1_converse`); for a fault there is the way down only. Both have ONE term below, in the compiler's first language (`up_lowerT_link`), so step 1 is stated from there and not from the source |
| no OVF end | yes | `up_srcInRange_typed` asks nothing about safety, and `compile_noovf` excludes OVF at every word state, not only on runs that return |
| no end out of room | yes | `up_roomy` is a fact of the word program and `roomy_noRes` of its runs; neither looks at how the loads are lowered. The same 400 bytes and 56 |
| **the memory at a fault** | **no** | clause (2) gives the status only. For a run that returns, `compile_x86_mem` ties the machine's cells to the source's last store; its twin for a run that faults is not written |
| **`compile_x86_mem` over `lower3`** | **no** | it is written over `lower3u`. The proof uses `lift3u` once, and `lift3` stands beside it with one premise less |
| the code's premises at the addresses | the way is there | RanUp.lean's five over `ctxOfU` and `lower3u`; here over `ctxOf` and `lower3`. `gszB` already counts the checks |
| the layout with a third region | mostly | `layU_ok` takes any store that starts at `from` or behind it. The cells in FRONT of `from` need the same lemma with a lower number |

**The memory at a fault, looked at.** The source's faulting state has a store; the simulation's relation holds there (`SRel.run` has `Layout` and `MemRel`), and the word machine's step into `.fault` changes no memory. `s2_run_R` already carries the relation and the region map along a run. What is open is one link: `match_fault` says that the IR gets stuck too and does not say that it does so at the same store. Its proof has that fact (the store's name is one and the same in it).

## The price
| step | builds |
|---|---|
| 1. `S2B/CheckedEnd.lean`, no program named: `match_fault` with the store; the fault end with memory; `compile_x86_mem`'s twin over `lower3`; both without OVF and RES | 1 to 2 |
| 2. `S2B/X86Uc.lean`: the two ends for this term, any store around the two buffers | 1 to 2 |
| 3. `S2B/RanUc.lean`: the raw cells, with one more region, the program that was printed (`p1c_prog`), a closed call on the input of the CVE | 1 to 2 |
| 4. the reds | 1 |

**4 to 7 builds; stop at 6.** If step 1 is not green at its second build, stop there and write why: it is the only step with a new idea, and it is worth having for every program of this folder.

## What would make it wrong
- A fault that is not a refused load. `p1u_fault_is_behind` says that each one is; the general theorem does not care.
- "Every other cell" is said of regions of cells that the caller names, 8 bytes wide and aligned, and not of every byte of the machine. The environment, the stack, the result buffer and the control block are the program's own and are written.
- The machine is x86lean's model, and T is tested, not proved, as on every page here.
