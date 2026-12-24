# RESULTS-S4-SUDO-RAN: the theorem about the old loop, at the addresses where its code was run (row 1072)

Scored 2026-12-22 by the 323rd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-S4-SUDO-RAN (f97c8a11; Addendum 1 before the first build). The file was written by the 322nd head. Five builds: bf-1418 red at one lemma, bf-1421 and bf-1422 two probes of it, bf-1423 green, bf-1424 the reds.

**In one sentence** (`p1_ran`): put l in the cells of `from`, set the registers and the control block as `s4/run_sudo.c` sets them and call the program at 0x200000000000; if one pass over l gives a text S for k arguments and `user_args` has room for S, the machine comes back to its caller with the status of a normal return,
S is in `user_args` with its last byte made a NUL, the cells behind it hold what they held, and l is still in `from`.

S is what the vulnerable loop writes, the right text or not.

Until now the theorem for this code (`p1_x86_any_out_reaches`, row 1068) had premises on the layout, on the code and on a store. The layout was proved at the runner's addresses (`layU_ok`, row 990); the five on the code were open. `p1_ran` has none of them left: it speaks of registers, of 64-bit words at addresses, of l, `size`, k and S.

## What is asked, and where it is met
| premise of `p1_ran` | |
|---|---|
| `Called l Lu ret0 s` | the machine at the call: `rip`, r14, rbx, r12, rsp, the return address, two bounds in the control block, four argument words, and l in the cells of `from`. The numbers are `run_sudo.c`'s. Nothing is asked of what is in `user_args`. That the runs start so is the check of row 990, on 1,003 of 1,003 inputs *(of the 14 fields it covers 13, with a probe in the program's place; the 14th, `stopped`, is the model's flag)* |
| `ilen` gives each instruction 1 to 15 bytes | `s4/EmitSudo.lean`'s table does (`ilen_ok`) |
| `size` and k in the signed 64-bit range, k not 0 as a word; l bytes; l and Lu at most 2^20 | |
| `p1Out l k = some S`, S at most Lu long | holds on 562 of the 1,003 inputs, 47 of them with the bug (row 1068's count) |

**A closed call** (`p1_ran_closed`, no premise): `from` holds `\` NUL `a` NUL, k = 1, at s4/'s lengths and addresses. The machine is back at its caller, the status says that all is well, and `user_args` starts with 0, 97, 0. The right text is 92, 0. (ClosedBugUp.lean has the same call at other lengths and another address.)

## Scores
| id | verdict | measured |
|---|---|---|
| RN1 | **HOLDS** | green at the second build of the file, the fourth of the row; 5 builds of 7. The six printed names on propext, Classical.choice and Quot.sound at most |
| RN2 | **HOLDS** | `size_bound`, `need_main` and `need_tbl` go through with `size`, k and the table left as variables; the whole file takes 24 s |
| RN3 | **HOLDS** | `called0` and `p1_ran_closed` *(since row 1093 with 0x77 in the cells of `user_args` before the call, so that the two NULs show as written: `RESULTS-S4-SUDO-RAN-FIXED.md`)* |
| RN4 | **HOLDS** | `layU_ok`'s text is s4/SudoStart.lean's, 94 lines compared token by token with the definitions in front of it; the table of lengths and its four helpers are EmitSudo.lean's |
| RN5 | **HOLDS** | bf-1424: three errors, at 12, 16 and 21, each of the kind pinned. One red was rewritten before its first build (Addendum 1) |
| RN6 | **HOLDS** | no Lean file that was there is edited, no heartbeat limit raised. (`tools/check_generated.py` has one line more since this pin; it is row 1071's) |

**The one error of bf-1418** was none of the doubts that the queue row listed in that form: Lean's own case split of the table of lengths, a match with 15 rows over nested patterns, runs out of recursion depth, and at 20,000 levels too (`attempts/IlenProbe1072.lean`), before any arithmetic
(`attempts/IlenProbe1072b.lean`, X1 and X2). `ilen_ok` takes cases on the instruction instead and reads each row by definition. The two probes stay in the tree, red.

## What it is not
- **That the bytes in memory are this program is a test, not a theorem:** the images decode to the 28,886 instructions that Lean printed (SD1), and two calls' programs differ in `size` and k only (SD2). The emitter's program and the theorem's are one function (`lower3u` is `lower3B false`), at one base. *(12-22, row 1073: a theorem now, `prog_same`, at every `size` and k, with the emitter's text copied by a script)*
- **The machine is x86lean's model.** The runs were under Rosetta 2, which is not an x86-64 processor.
- On the other 441 inputs it says nothing: the text is not there or does not fit. On 324 of them the bug is hit.
- The number of steps is not given.
- Of memory outside the two buffers nothing is said but the status and the two words of the answer.
- The old loop only. The two fixed programs of `s4/` have no such theorem yet. *(Later on 12-22 they have: `RESULTS-S4-SUDO-RAN-FIXED.md`.)*
- The loop in packed form, not sudo; T is tested, not proved; a cell of 64 bits holds one byte.
- *Read by another head the same day (row 1073): the statement holds, the numbers in it are the C file's, and the counts are the same by the reader's own code. None of the 1,003 inputs fails a premise on k or on a length: the 441 fail on the text alone.*
