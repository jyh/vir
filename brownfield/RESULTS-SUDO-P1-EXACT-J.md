# RESULTS-SUDO-P1-EXACT-J: what the compiled loop of CVE-2021-3156 writes, the bug's inputs among them (rows 1063 and 1064)

Scored 2026-12-21 by the 320th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-EXACT-J (57ba12b2, with the price; Addendum 1 before the red build). Two builds: bf-1407 green, both files at the first build; bf-1408 the reds. The function is sudo 1.9.5p1's
loop, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1_x86j_any_out_reaches`): for any `from` of bytes and any k that is not 0 as a word, where the one pass over those bytes gives a text S that fits `user_args`, and with room for its frames (472 bytes of environment and 72 of stack), the x86 code that our compiler makes of the old loop ends with `user_args` returned and S in it, cell by cell, its
last byte made a NUL.

Until now that was a theorem only where no argument hits the bug, and there S is the right text. Now it covers the inputs that hit it and overrun nothing. On those S is NEVER the right text (`wrong_text`, RESULTS-SUDO-P1-EXACT; `text_cases` of `attempts/Read1062Probe.lean` for every S, with nothing assumed of `from`): it has a NUL in a cell where the right one has a backslash.

## The theorems
| file | names | what they say |
|---|---|---|
| `Brownfield/SudoP1ExactJ.lean` | `p1j_safe_iff`, `p1j_runs`, `p1j_fault_is_behind`, `p1j_exact_iff`, `p1j_right_iff`, `p1j_value` | row 1061's six over the HARDENED term, with one premise more: the cells of `from` are bytes |
| `Brownfield/S2B/X86UpjAny.lean` | `p1_x86j_any_value`, `p1_x86j_any_out` | at the machine: the returned value; and with it every cell of `user_args`. Or a resource exit |
| | their `_total` and `_reaches` forms | no run is assumed; and with room for its frames there is no resource exit |

Where `p1Out` has no text that fits, the source faults (`p1j_safe_iff`), and no theorem says anything of the code there. What the code of the PLAIN old loop does then was run and not proved: `s4/RESULTS-S4-SUDO.md`.

## Scores
| id | verdict | measured |
|---|---|---|
| XJ1 | **HOLDS** | both at bf-1407, the first build of either; the 15 printed names on propext, Classical.choice, Quot.sound |
| XJ2 | **HOLDS** | the six statements differ from row 1061's in `hbyte` and the term's name alone, token by token (a script that reads the two files and not the generator) |
| XJ3 | **HOLDS** | the same script on the six x86 theorems: the premises hsz, hk, hne, hseg, hnb and hSD became hk, hS and hL, and `joinS fr ff 0 zs` became S; nothing else |
| XJ4 | **HOLDS** | 16 of 16; none new by hand |
| XJ5 | **HOLDS** | the `example` at the end of X86UpjAny.lean |
| XJ6 | **HOLDS** | bf-1408, 2 errors, at 17 and 26. XJR1's message is about an `rfl` and does not show the goal; what it stands on is that its text is the green `s3_10`'s but for the byte fact |
| XJ7 | **HOLDS** | no Lean file or tool that was there before the pin is changed (`git diff --diff-filter=MDR`); no heartbeat limit raised |

**The price was right about the reason and high in the number:** 3 to 5 builds, and it took 2. The old domain entered the chain in one theorem; the proof that the numbers are in range never had it.

## Row 1065: called on an input that hits the bug (Addendum 2; two builds: bf-1409 green, the first build; bf-1410 the reds)
`Brownfield/S2B/ClosedBug.lean`. `from` is 16 cells: backslash, NUL, `a`, NUL, and `x` from there on. k = 1, so its one argument is a lone backslash, and the rest lies behind it. `user_args` is 4 zero cells. The right text is backslash, NUL.

| name | says |
|---|---|
| `p1_bug_at` | `p1_x86j_any_out_reaches` at closed terms: the compiled loop ends with `user_args` returned and the cells of NUL, `a`, NUL. No premise is left |
| `p1_bug_cells` | the three cells as numbers: 0, 97, 0, at some step. (The four cells are 0 before the call too, so only the 97 shows a write there; the same call of the program that is not hardened has 0x77 in them: `p1_ran_closed`, *row 1093*.) That the machine has returned at that step is in `p1_bug_at`, and `bug_returned` (`attempts/Read1062Probe.lean`) has the two in one |
| `bugB` | the argument hits the bug, so the input is outside of row 745's x86 theorems |

The loop has stepped over the argument's end and copied what lies behind. It fits, so nothing is overrun, and the returned pointer is the one that a good run returns. The C compiled by clang leaves the same cells there, and so do T's plain term and its hardened one (one run of each, not proved: `logs/sudo1062-p1-hardened.log`).

| id | verdict | measured |
|---|---|---|
| XB1 | **HOLDS** | bf-1409, 6.6 s; the five printed names on the three axioms at most |
| XB2 | **HOLDS** | bf-1410, 2 errors, at 13 and 17: `… = 92` is false, and `hitsBug … = false` is false |

## What it is not
- **The model of x86, not a processor;** and the compiler's output as Lean has it. **The code of this term, the hardened one, has not been run as bytes:** the "original" of `s4/` is the plain term's. No theorem here speaks of that one. *(Those of `RESULTS-SUDO-P1-EXACT-UP.md` do, the same day.)*
- **Nothing is said of the machine's memory outside of `user_args`.** For the term it is (`p1j_runs`: `from` is as it was, and there is no third region); at the machine the statement reads the cells of `user_args` alone. *(The cells of `from` come by the same lemma: `p1_x86j_any_out_from`, `attempts/Read1062Probe.lean`. Of memory that belongs to neither buffer nothing is said.)*
- T is tested, not proved; the packed form of the loop, not sudo; k is not 0. The answer "`user_args`" is two words at the machine, 1 (not NULL) and 0 (the offset), and not an address in a register.
- *Read by another head the same day (row 1062): the statements hold. The room for the frames was missing in the sentence at the top. T's hardened term was also run on every `from` of 1 to 5 cells over NUL, `a`, backslash and space, 19,871 cases with every k and size: 0 differ from `p1Out`,
  in the value or in the place of the fault; 405 of them hit the bug and return, none with the right text (`tools/sudo_p1_hardened.py`).*
