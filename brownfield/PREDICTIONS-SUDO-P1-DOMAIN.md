# PREDICTIONS-SUDO-P1-DOMAIN: on which inputs does sudo 1.9.5p1's loop go wrong, exactly? (row 1059)

Written 2026-12-21 by the 319th vir head, on local branch `brownfield-p1dom` (from `brownfield-cjson` af7e08d3), before the tool below is written. No Lean is run in this row. The program is `unescape_packed` (object-SUDO/unescape_packed.c, the loop of
CVE-2021-3156, public and fixed since January 2021), and its fixed form is p2.

**What is there.** `unesc_packed_p1_value` (row 704): where no argument hits the bug and the right text S fits `size`, p1 returns S as p2 does. Row 704 measured both programs on 60,605 cases, native and in T's interpreter, against a model with bounds (tools/sudo_item5.py,
`model`), and all three agreed on every case. The bug is refuted in Lean at two inputs. What p1 does on ALL the others is stated nowhere.

**The question.** For cJSON the answer was one line: safe exactly on the closed texts. Is there such a line here?

## The spec, one pass over the cells of `from` (to be written in Python in tools/sudo_p1_domain.py)
`p1Out k l`, the text that p1 writes when it still has k arguments to read and l is what is left of `from`; `none` where it reads behind `from`:
- k = 0: the empty text.
- k + 1: at a NUL, a space and then `p1Out k` of the rest; at a backslash whose next byte is not a space of the C locale, that next byte WHATEVER IT IS, a NUL too, and on behind it; at any other byte, the byte. At the end of the cells: `none`.

The claim: with a `user_args` of D cells p1 is safe if and only if `p1Out k from = some S1` and 1 ≤ |S1| ≤ D, and then `user_args` holds S1 with its last byte made a NUL. (|S1| ≥ 1 says k ≥ 1: for k = 0 it writes at -1.)

## Predictions
Populations: A and B of row 704 (exactly k arguments in `from`; the same with two more bytes, `a` and a NUL, behind them), and C, new: k arguments asked for and one or two whole arguments more behind them, at sizes around |S| and |S1|.

| id | prediction |
|---|---|
| SX1 | The claim holds of row 704's model on every case of A, B and C: which runs are safe, and every cell. |
| SX2 | The native C, unsanitised, with a guard page behind each of the two buffers, does what the model says on every case of A and of C: the result, the cells, and which buffer is overrun first, at its first cell behind. |
| SX3 | On A every case with an argument that hits the bug faults: 0 of them return. So where `from` holds exactly k arguments, p1 is safe if and only if no argument hits the bug and |S| ≤ D. (Each hit eats the NUL that ends its argument, and k NULs are asked for.) The row's own text, "with a `size` large enough it returns a wrong text", is then true only where more bytes lie behind the arguments. |
| SX4 | On B and C, a case that hits the bug and returns never returns the right text: 0 of them. So p1 agrees with p2 exactly where no argument hits the bug and S fits. |
| SX5 | In T's term every fault with D ≥ 1 is a refused LOAD, of the first cell behind one of the two buffers: `from` in block 3, `user_args` in blocks 9 and 10 (T's probe for `to++`). Three doors and no other, so the predicate of TripleF.lean, which speaks of loads only, is enough. |
| SX6 (each must fail somewhere) | Four wrong specs: W1 the escaped NUL ends the argument; W2 the escaped NUL is not written; W3 |S1| < D in the place of |S1| ≤ D; W4 the bug's clause put to the right text (`p1Out` := S). |

## Known from reading, so not predicted
Row 704's proof keeps its two loops inside of two theorems (`d3V`, `d1V`); only blocks 8, 9, 10 and 12 have a lemma of the form "from the next block to this one". So `faultise` has four lemmas to read here, where cJSON gave it 20.

## Then the price
What a theorem "p1 is safe if and only if ..." would take: which blocks need a lemma of their own, which exits no input of row 704's domain takes, how many doors, and what `load_outF` lacks for two regions. A yes or a no.

*Scored the same day in RESULTS-SUDO-P1-DOMAIN.md: SX1 to SX6 HOLD.*
