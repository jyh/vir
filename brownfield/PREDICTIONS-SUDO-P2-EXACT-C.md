# PREDICTIONS-SUDO-P2-EXACT-C: the fixed loop's exact domain over the terms that are COMPILED, and what their x86 code returns there (row 1074)

Written 2026-12-22 by the 324th vir head, on local branch `brownfield-p1dom`, before the tools and before any build of the objects below. Row 1071 has the exact domain of the fixed loop of sudo 1.9.5p2 (`p2_safe_iff`) over T's term with its two capabilities written in. The compiler takes them as variables, and it has two such terms:
the plain one (`UV.eUv'`, `--cap-var --movechk`) and the hardened one (`UJ.eUj'`, with `--poison-join --movechk-formed` too). For their x86 code the layer has a theorem only where the k arguments are there and `size` is at most the buffer (`unesc_x86`, `unesc_x86j_out`), and for the plain one only of the returned pointer.
The row stops at 6 builds.

## The objects
1. `Brownfield/SudoP2ExactUv.lean` (names `p2v_…`) and `Brownfield/SudoP2ExactUj.lean` (`p2j_…`), by `tools/mk_sudo_p2_exact_c.py` from SudoP2Exact.lean: the steps, the doors, the two inductions, the claims and the four closed instances. The first by renames alone. The second with one premise more, `hbyte`: the cells of `from` are bytes.
   Part 5 of the source, the comparison with the old loop, is not copied.
2. `Brownfield/S2B/X86UvAny.lean` (`p2_x86_any_…`) and `Brownfield/S2B/X86UjAny.lean` (`p2_x86j_any_…`), by `tools/mk_x86_u_any.py` from X86UpAny.lean: on the whole domain of `p2_safe_iff` the code returns the answer, `user_args` or NULL, with the cells of `user_args` and of `from`; the `_total` and `_reaches` forms.
3. `attempts/SudoP2ExactCRed.lean`.

## Predictions
| id | prediction |
|---|---|
| UC1 | The four files are green within 3 builds in all, and the row is done within 6. Each printed name on propext, Classical.choice and Quot.sound at most. |
| UC2 | The statements of the first file of 1 are SudoP2Exact.lean's but for the term's name; those of the second have `hbyte` and nothing else more (a script that reads the files and not the generator compares them). |
| UC3 | The x86 statements are X86UpAny.lean's but for the program's names, the text's two parts (`p2Out … = (S, dn)`), the domain (`Safe`), the answer (`vOut`) and the cells (`hOut`); with room for 54 words and 1 frame (plain), 65 and 2 (hardened), in the place of 50 and 1. |
| UC4 | `faultise` takes the same 16 steps and 4 doors, twice. |
| UC5 (it can fail) | The byte facts that the hardened stepper wants are those of the p1 twin and no others: the cell at o for blocks 3, 4 and 12, the cell at o + 1 for blocks 5 to 8. Blocks 13 to 17 read no cell of `from` and need none. |
| UC6 (it can fail) | Reds, one error each: the plain claim used for the hardened term; a domain without its second half (done and it fits, and nothing else) taken for the whole one; the first `size` bytes with the last made a NUL, for a run that returns NULL. |
| UC7 | No Lean file that is there now is edited and no heartbeat limit is raised. Of the tools one is: the list of compare modes in `tools/check_generated.py`. |

## What would show it wrong
A run that returns NULL. The x86 theorems that are there cover it only where the arguments are there and `size` is too small; here it returns NULL also where `from` does not hold k arguments, and there the word run must still not fault. That rests on `p2v_claim` alone, which is a claim about every state of the run, so it should go through; if the link from the
source's runs to the machine's asked anywhere for the arguments (`Seg`), it would show here.

## Addendum 1 (2026-12-22, the same head; before any build of the reds, and before the four files have been built)
`attempts/SudoP2ExactCRed.lean`: `saltbuild EXIT=1` with exactly three errors, at 17 (UCR1), 22 (UCR2) and 27 (UCR3), each a type mismatch at the term.
The statements were compared before the build, by a script that reads the files and not the generators: 13 and 13 of the source files, 9 and 9 of the x86 files, 0 differ; `hbyte` once in each claim of the hardened ones; a wrong room is seen.

*bf-1426, the first build: 1 is green, both files, the 20 printed names on the three axioms, 16 steps and 4 doors taken by `faultise` in each. 2 is not built: X86UvAny.lean and X86UjAny.lean stop at their imports, since SudoP2ExactUv.lean and TotalUv.lean each make the twin `UV.TVdv.tot` (`UJ.TVdv.tot` in the other pair).
The generator now imports TotalUv.lean and TotalUj.lean in 1, whose twins `totalise` then takes; no statement changes. One build of 6 is spent.*
