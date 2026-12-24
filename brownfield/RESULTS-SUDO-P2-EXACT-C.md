# RESULTS-SUDO-P2-EXACT-C: what the compiled FIXED loop of sudo 1.9.5p2 returns, wherever its source is safe (row 1074)

Scored 2026-12-22 by the 325th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P2-EXACT-C (807d228a; Addendum 1 before the red build). The files were written by the 324th head. Three builds: bf-1426 green on the two source files and stopped at the imports of the two x86 files; bf-1427 green, all four; bf-1428 the reds.
The function is the loop as sudo has had it since January 2021, in the packed form of `object-SUDO/unescape_packed_fixed.c`.

**In one sentence** (`p2_x86_any_out_reaches`): for any `from`, any `size` and any k that is not 0 as a word, where the source is safe, and with room for its frames (432 bytes of environment and 56 of stack), the x86 code that our compiler makes of the fixed loop ends with `user_args` returned, the text in it and its last byte made a NUL,
where the k arguments come to their end inside of the room; else with NULL returned and the first `size` bytes of the text in the buffer. The cells of `user_args` behind that and all of `from` are as they were.

Until now the x86 theorems about these two programs asked for the k arguments to be there, so a call with fewer arguments than k was in none of them, though it is safe wherever the room runs out first, and returns NULL; and for the plain program they gave the returned pointer alone (`unesc_x86`) and not the cells.

## The theorems
S is the text that one pass over `from` gives for k arguments, and `dn` says whether the arguments come to their end (`p2Out`). `Safe` is the domain of RESULTS-SUDO-P2-EXACT: done and S fits `user_args`, or `size` less than the length of S and at most the cells of `user_args`. Outside of it the source faults, and nothing is said of the code.

| file | names | what they say |
|---|---|---|
| `Brownfield/SudoP2ExactUv.lean` | `p2v_safe_iff`, `p2v_safe_iff_fits`, `p2v_runs`, `p2v_fault_is_behind`, `p2v_value`, `p2v_callers_size` | row 1071's six over the PLAIN term that is compiled, premise for premise |
| `Brownfield/SudoP2ExactUj.lean` | the same with `p2j_` | over the HARDENED term, with one premise more: the cells of `from` are bytes, as they are in C. *(Row 1076: it is needed. In T's interpreter this term stops at a cell of 353 that the run reads, and the plain term goes on. It asks more than the run does: a cell that is not read may hold anything, and the premise is about all of them)* |
| both | `_V1`, `_short_null`, `_short_fault`, `_lie_fault` | row 1071's four closed calls |
| `Brownfield/S2B/X86UvAny.lean`, `X86UjAny.lean` | `p2_x86_any_value`, `p2_x86_any_out`; `p2_x86j_any_...` | at the machine: the returned value; and with it every cell of `user_args` and every cell of `from`. Or a resource exit |
| | their `_total` and `_reaches` forms | no run is assumed; and with room for its frames (hardened: 520 bytes and 72) there is no resource exit |

**"`user_args` returned"** is said in the compiler's own form: the answer is two words, 1 and 0 (not NULL, at offset 0 of `user_args`), or 0 and 0 for NULL. It is not an address in a register, as a C caller would have it.

## Scores
| id | verdict | measured |
|---|---|---|
| UC1 | **HOLDS** | the two source files at bf-1426 and the two x86 files at bf-1427, two builds in all; the row took 3 of 6. The 38 printed names on propext, Classical.choice and Quot.sound at most |
| UC2 | **HOLDS** | 13 statements of each source file against SudoP2Exact.lean's, 0 differ; `hbyte` once in each claim of the hardened ones and nothing else more. Compared by a script that reads the files and not the generator (it is not in this tree; the generator's list of renames is, `tools/mk_sudo_p2_exact_c.py`) |
| UC3 | **HOLDS** | the same on the nine x86 statements of each file against X86UpAny.lean's, 0 differ but for what the pin lists; a wrong room was put in and seen |
| UC4 | **HOLDS** | 16 steps and 4 doors, in each of the two files (bf-1426) |
| UC5 | **HOLDS** | the byte premise is in the steps from blocks 3, 4 and 12 (the cell at o; in the refused store at 12 too) and from 5 and 6 (the cell at o + 1; the step from 6 runs through 7 and 8), and in no other |
| UC6 | **HOLDS** | bf-1428: three errors, at 17, 22 and 27, each a type mismatch at the term, as pinned |
| UC7 | **HOLDS** | no Lean file that was there is edited and no heartbeat limit is raised (`git diff --diff-filter=MDR` from the pin); of the tools, `tools/check_generated.py` has the four new compare modes in its list |

**A miss:** the first build stopped at the imports of both x86 files. Two files each made the same twin of a lemma, and Lean refuses to load both. The cure is one import more in the generated source files; no statement changed.

## What it is not
- **Where the source is not safe no theorem says what the code does.** `p2v_short_fault` and `p2v_lie_fault` are two such calls: `from` ends early and there is still room, or `size` is more than the buffer. The compiled code has no check of either.
- The theorem is about the model of x86 and not about a processor. At the addresses where `s4/` ran the two programs its premises on the code are proved too, `p2_ran` and `p2j_ran`: `RESULTS-S4-SUDO-RAN-FIXED.md`.
- "Safe" is said of the source's term. There a write behind `user_args` is a refused load, because T asks for the cell before `to++` writes to it; the C has only the write.
- At the machine `size`, k and every cell of the store are in the signed 64-bit range (and `size` and k are read as unsigned words, as the C's `size_t` is: a negative `size` is a very large one), and the premises on the layout, on the code and on the call are those of the older x86 theorems.
- Of memory that belongs to neither buffer nothing is said.
- T is tested, not proved; the packed form of the loop, not sudo; k is not 0; a cell of 64 bits holds one byte.
- *Read by another head the same day (row 1076): the statements hold and no score changes. The reader's own model of the C agrees with `p2Out`, `Safe`, the answer and the cells on 1,310,640 small cases and 240,000 random ones. Added by the read: at the machine NULL is the answer if and only if the room runs out (`null_iff_room`, `attempts/Read1076Probe.lean`, bf-1433).*
