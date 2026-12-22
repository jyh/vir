# RESULTS-SUDO-P1-DOMAIN: where the loop of CVE-2021-3156 goes wrong, exactly (row 1059)

Scored 2026-12-21 by the 319th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-DOMAIN (fb9b8a32). No Lean was run: this is a census and a price, no theorem. *(The theorem was proved the same day: RESULTS-SUDO-P1-EXACT.)* The run is `logs/sudo1059-p1-domain.log`, 13 seconds, by `tools/sudo_p1_domain.py`.
The function is sudo 1.9.5p1's loop, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence:** with exactly its k arguments in `from`, k ≥ 1, the old loop is safe if and only if no argument ends in an unescaped backslash and the right text fits; every other such input makes it read or write behind a buffer.
*("k ≥ 1" was added after a non-author read, row 1061: with k = 0 the loop writes in FRONT of `user_args`.)*

"Unescaped" is `hitsBug` of row 704: the scan stands on the argument's last byte, and that byte is a backslash.

## The spec
`p1Out k l` (one pass over the cells of `from`, in the predictions page) is the text that the loop writes, or `none` where it reads behind `from`. The run is safe if and only if `p1Out k from = some S1` and 1 ≤ |S1| ≤ D, with D the cells of `user_args`; then `user_args` holds S1,
its last byte made a NUL. The loop never looks at its parameter `size`.

## The table (93,131 cases)
| population | hits the bug | S fits | what the old loop does | cases |
|---|---|---|---|---|
| A: exactly k arguments | no | yes | returns the right text | 16,382 |
| | no | no | faults | 16,381 |
| | yes | either | **faults, always** | 7,640 |
| B: `a` and a NUL behind them | no | yes | returns the right text | 16,382 |
| | yes | yes | faults 2,019, **returns another text 1,801** | 3,820 |
| C: whole arguments behind them | no | yes | returns the right text | 18,344 |
| | no | no | faults | 9,172 |
| | yes | either | faults 3,012, **returns another text 1,998** | 5,010 |

Why A has no wrong text: each hit eats the NUL that ends its argument, and the loop asks for k NULs, so it runs out of `from`. In sudo itself more bytes lie behind the arguments, and it goes on; that is B's and C's case.

## Scores
| id | verdict | measured |
|---|---|---|
| SX1 | **HOLDS** | 0 of 93,131 differ from row 704's model, result and cells |
| SX2 | **HOLDS** | 0 of 72,929 (A and C) differ in the native C at -O0 between two guard pages: result, cells, and which buffer is overrun first and where |
| SX3 | **HOLDS** | A: 0 of 7,640 return. The queue row's own text ("with a `size` large enough it returns a wrong text") holds only where bytes lie behind the arguments |
| SX4 | **HOLDS** | B and C: 3,799 return, 0 of them the right text |
| SX5 | **HOLDS** | T's term: 0 differ of the 82,839 run (the others have D = 0); every fault is a refused load of the first cell behind a buffer: `from` in block 3 (6,207), `user_args` in block 9 (1,746) and block 10 (19,979) |
| SX6 | **HOLDS** | each fails somewhere: W1 11,481, W2 6,608, W3 26,553, W4 11,541. W2 cannot fail on A, where every hit faults |

*After the first run the tool said NOT ALL: it asked that each wrong spec fail on every population, and the pin says somewhere. That rule was changed, and nothing else; the second run prints the same numbers.*

## The price of the theorem
What it would say: with a NUL in the last cell of `from` and k ≥ 1, no state of the run faults if and only if `p1Out k from = some S1` and |S1| ≤ D; then the run returns, with S1 in `user_args`; and where `from` holds exactly k arguments, that is `NoBug` and |S| ≤ D.

| part | builds | from what |
|---|---|---|
| `p1Out` in Lean; it is `joinS` where nothing hits the bug, and `none` where a hit is and only k NULs are | 1–2 | lists only |
| the blocks as steps, "from the next one to this one", at any t: 1 to 3, 3 to 8, 9 or 10, 8 to 9, 9 to 3, 10 to 1, and 12; then one induction over the cells | 2–4 | the texts of `d3V` and `d1V` (row 704), which hold their loops inside; blocks 8, 9, 10 and 12 have their lemma |
| three doors (blocks 3, 9, 10); the refused load beside another region, left and right (`load_outF` knows one region alone); `faultise` over the steps; the induction | 2–3 | GreenCjF.lean's shape; cJSON's took 6 |
| the two "if and only if", the two inputs of RefuteUnescD6 as instances, the reds | 1–2 | |
| **in all** | **6–11** | |

- **No block needs an exit that row 704 left out.** The escape of a NUL goes the way of any escaped byte (blocks 5, 6, 8, 9). What row 704's proof lacks is that case in its induction, not a block.
- **No rule without a fault twin is in the way:** of the six, row 704's proof uses `ret_rule'`, in block 12, where the run returns and nothing faults.
- k = 0 is outside: there the loop writes in front of `user_args`, T's probe asks for cell -2, and that is a fourth door. The theorem would ask for k ≥ 1.

**Recommendation: yes, at a low priority.** Row 704's value theorem and the two refutations become three instances of one statement, and it is the first use of `faultise` on two regions. The stop: 12 builds.

## What it is not
- The function in its packed form (k arguments in one block of memory), not sudo, and nothing about what an overrun can be used for.
- Arguments of at most 3 bytes over 9 byte values. The spec is a claim about every input only once it is a theorem.
- The author's own instrument: the model is row 704's, but the spec, the populations' third part and the guard pages are new. *Read by another head the same day (row 1061), which holds SX1 to SX6: 114,991 cases of its own, every string of up to 6 cells over NUL,
  `a`, backslash and space, whatever its last cell is, every k and every D: 0 differ from the spec, native or in a loop written anew from the C.*
- *Every `from` here ends in a NUL. It need not: with any last cell the spec holds, and T's term has one door more, block 5, the look at the byte behind a backslash (that read's finding). In A `user_args` is overrun by the space alone, never by a copied byte: the sizes there are
  0, |S| - 1, |S| and |S| + 1.*
- *The price's "have their lemma": those lemmas have their post fixed and speak of `size`; the theorem proves them again for any post, about the cells (PREDICTIONS-SUDO-P1-EXACT).*
