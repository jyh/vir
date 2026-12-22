# PREDICTIONS-SUDO-P1-EXACT-UP: what the code that was RUN writes where the bug is hit (row 1068)

Written 2026-12-21 by the 321st vir head, on local branch `brownfield-p1dom`, before the tools and before any build of the objects below. Row 1064 has the exact domain, and what the x86 code writes on it, for T's HARDENED term of sudo 1.9.5p1's loop. The machine code that `s4/` ran is the PLAIN
term's (`eTyUp`: `--cap-var --movechk`). For that one the layer has a theorem only away from the bug, and only of the returned pointer (`unesc_p1_x86_value`). `s4/RESULTS-S4-SUDO.md` says: "Where the bug fires, no theorem says what the unchecked original does. That it does what the C does is a test."

The queue row planned `X86OutUp.lean` first, by `mk_x86_out_gen.py`. It is not needed: X86UpjAny.lean, retargeted, has the memory in it. What the row did not say: there are three terms, and not two. Row 1061's claims are over the term with its two capabilities written in; the compiled one takes them as variables
(`UP.eUp'`). So the claims are made a third time, by a script, as for the hardened term.

## The objects
1. `Brownfield/SudoP1ExactUp.lean`, by `tools/mk_sudo_p1_exact_up.py` from SudoP1Exact.lean: renames alone. Names `p1u_…`.
2. `Brownfield/S2B/X86UpAny.lean`, by `tools/mk_x86_up_any.py` from X86UpjAny.lean: `p1_x86_any_value`, `p1_x86_any_out`, their `_total` and `_reaches` forms. Without `hbyte`; and the three `_out` forms say one thing more, that the cells of `from` are as they were (row 1062's read showed the way).
3. `Brownfield/S2B/ClosedBugUp.lean`: the closed call of ClosedBug.lean (the same store, layout and machine) with the plain program.
4. `s4/sudo_p1_covered.py`: the machine code of `s4/`, run on the inputs that the theorem covers, against the theorem's text.
5. `attempts/SudoP1ExactUpRed.lean`.

## Predictions
| id | prediction |
|---|---|
| XU1 | 1, 2 and 3 are green within 3 builds in all; each printed name on propext, Classical.choice and Quot.sound at most. The row stops at 5. |
| XU2 | The claims of 1 are those of SudoP1Exact.lean but for the term's name: no premise more, no premise less (a script compares them). |
| XU3 | The x86 statements are X86UpjAny.lean's but for the program's names, without `hbyte`, with room for 50 words and 1 frame in the place of 59 and 2, and with the cells of `from` in the `_out` forms (a script compares them). |
| XU4 | `faultise` takes the same 12 steps and 4 doors. |
| XU5 | The closed call: the plain code ends with `user_args` returned and 0, 97, 0 in it, at one and the same step, and the 16 cells of `from` are as they were. No premise is left. |
| XU6 (it can fail) | Of the 1,003 inputs of `s4/`, 562 have a text that fits: 515 without the bug and 47 of the 371 with it. That is every input on which the C original stays inside of its memory, and no other (`s4/`'s SD6: it leaves it on 441). On each of the 562 the machine code leaves the theorem's text in `user_args`, nothing else changed; on the 47 it is not the right text. |
| XU7 (it can fail) | Three reds, one error each: the text with its first byte dropped; 92, the right text's byte, in the closed call's first cell; the plain claim used for the hardened term. |
| XU8 | No Lean file or tool that is there now is edited; no heartbeat limit is raised. |

*The two counts of XU6 were computed from the spec and from the list of inputs, with no machine code run, before this page was committed.*

## What would show it wrong
A block of the plain cap-var term whose text the renames do not reach: its stepper is `vrunV`, as in row 1061, and its capability is bound by a `let` first, as in row 1064. Each has gone through, but not the two together for these steps.

*bf-1413: the three files are green at the first build, all in one (9.6 s, 2.4 s, 1.9 s); the 17 printed names on the three axioms.*

## Addendum 1 (after bf-1413; before the red file is built)
`attempts/SudoP1ExactUpRed.lean`, bf-1414: `saltbuild EXIT=1` with exactly 3 errors. XUR1 (the text with its first byte dropped), line 17, a type mismatch. XUR2 (the right text's 92 in the first cell), line 24, "`decide` proved that the proposition … is false". XUR3 (the plain claim for the hardened term), line 30,
a type mismatch.
