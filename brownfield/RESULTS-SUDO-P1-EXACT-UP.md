# RESULTS-SUDO-P1-EXACT-UP: what the code that was RUN writes where the bug of CVE-2021-3156 is hit (row 1068)

Scored 2026-12-21 by the 321st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-EXACT-UP (a8601367; Addendum 1 before the red build). Two builds: bf-1413 green, the three files at the first build; bf-1414 the reds. The function is sudo 1.9.5p1's loop, public and fixed since
January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1_x86_any_out_reaches`): for any `from` and any k that is not 0 as a word, where the one pass over the bytes of `from` gives a text S that fits `user_args`, and with room for its frames (400 bytes of environment and 56 of stack), the x86 code that our compiler makes of the old loop, the program
whose bytes `s4/` ran, ends with `user_args` returned, S in it, its last byte made a NUL, and `from` as it was.

Until now the layer had, for this program, the returned pointer alone, and only where no argument hits the bug (`unesc_p1_x86_value`). Row 1064 had the wider theorem for the hardened program, whose code was never run as bytes.

## The theorems
| file | names | what they say |
|---|---|---|
| `Brownfield/SudoP1ExactUp.lean` | `p1u_safe_iff`, `p1u_runs`, `p1u_fault_is_behind`, `p1u_exact_iff`, `p1u_right_iff`, `p1u_value` | row 1061's six over the term that is compiled, premise for premise |
| `Brownfield/S2B/X86UpAny.lean` | `p1_x86_any_value`, `p1_x86_any_out` | at the machine: the returned value; and with it every cell of `user_args` and every cell of `from`. Or a resource exit |
| | their `_total` and `_reaches` forms | no run is assumed; and with room for its frames there is no resource exit |
| `Brownfield/S2B/ClosedBugUp.lean` | `p1u_bug_at`, `p1u_bug_returned` | the call of ClosedBug.lean (backslash, NUL, `a`, NUL, `x`…; k = 1) with this program, no premise left: at one and the same step it has returned and `user_args` holds 0, 97, 0. The right text is 92, 0 |

There are three terms of this loop, and not two. Row 1061's has the two capabilities written into it; the compiled one takes them as variables; the hardened one is that with its checks. So the claims were made a third time, by a script (`tools/mk_sudo_p1_exact_up.py`). No premise about bytes is needed here: this term does not ask.

## The runs (`s4/sudo_p1_covered.py`, `s4/logs/sudo1068-covered-001.log`, 8 seconds)
Of the 1,003 inputs of `s4/`, 371 with the bug:

| the text for k arguments | without the bug | with it |
|---|---|---|
| is there, and fits `size`: **covered** | 515 | **47** |
| does not fit, or is not there | 117 | 324 |

- **The 562 that are covered are the inputs on which the C original stays inside of its memory, one for one:** 1,003 of 1,003 agree.
- On each of the 562 the machine code returns `user_args`, leaves the theorem's text and changes no other cell that the runner looks at. On the 47 it is a wrong text.
- Controls: the same test passes on none of the other 441, and on none of the 562 with one byte of the text changed.

## Scores
| id | verdict | measured |
|---|---|---|
| XU1 | **HOLDS** | all three at bf-1413, the first build; the 17 printed names on propext, Classical.choice, Quot.sound |
| XU2 | **HOLDS** | ten statements, 0 differ, token by token (a script that reads the two files and not the generator) |
| XU3 | **HOLDS** | the same on nine: `hbyte` gone from each, 50 for 59 and 1 for 2 in the `_reaches` forms, the cells of `from` in the three `_out` forms; nothing else |
| XU4 | **HOLDS** | 16 of 16 |
| XU5 | **HOLDS** | `p1u_bug_at`, `p1u_bug_returned` |
| XU6 | **HOLDS** | 562 = 515 + 47, and 562 of 562 |
| XU7 | **HOLDS** | bf-1414, 3 errors, at 17, 24 and 30, of the kinds pinned |
| XU8 | **HOLDS** | between the pin and bf-1414 no file that was there before is changed (`git diff --diff-filter=MDR`) but the pin's own page, by its addendum; no heartbeat limit raised |

**A miss, before any build:** four counts of renames in the first generator were estimated and not asked of the file (23, 20, 14 and 13 for 25, 22, 15 and 12). The tool refused itself, as it is made to.

## What it is not
- **On 324 of the 371 inputs with the bug no theorem says what the code does.** There the source faults (`p1u_safe_iff`), the compiled code has no check, and it reads or writes behind a buffer. That it then does what the C does is a test (`s4/RESULTS-S4-SUDO.md`).
- **The theorem is about the model of x86, and the runs are runs.** At the runner's addresses the premises on the code are still not proved (`s4/RESULTS-S4-SUDO-START.md`); Rosetta 2 is not an x86-64 processor.
- Of memory that belongs to neither buffer nothing is said.
- `user_args` starts as zeros in the runs, so a cell where 0 is written does not show there. In the theorem it does.
- T is tested, not proved; the packed form of the loop, not sudo; k is not 0; a cell of 64 bits holds one byte.
- Its author's own: no other head has read it yet.
