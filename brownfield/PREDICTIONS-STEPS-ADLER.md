# PREDICTIONS-STEPS-ADLER: how soon zlib's adler32_z returns (STATUS-vir row 996)

Written 2026-12-19, before any line of the checker's twin or of the instance was written. Every number below comes from
`probes/steps2/adler_claims.py` run on `logs/bf-1219.log`, the log of `probes/steps2/AdlerPaths.lean` (its output is
`probes/steps2/adler_claims.out`); none was worked out by hand. The table of claims (`design_for`: which words, which rates, which
intervals) is a choice; the least `a` of each claim, the bound and the controls are derived from the prices the printer printed.

## The gap
`adler_x86_reaches` (row 991) says that the compiled adler32_z reaches its answer after some number of x86 steps, and gives no number.
`crc32_x86_steps` (row 992) gave one for crc32_z with the checker of `StepsCheck.lean`, which follows one word of the dispatcher's
argument. Wanted for adler32_z: `a + b * len`, with a and b written out.

## What the printer shows (bf-1219, the compiled dispatcher read with StepsCheck's own `cost`)
- 31 labels, 0 to 30; label 30 returns (price 1,213). The main code calls label 0 at price 82, with len in word 2.
- Four loops. Three count len, in word 5, alone: `while (len >= 16)` (labels 23 and 24, 10,369 a trip of 16 bytes), and two
  `while (len--)` loops (10 and 11 for len < 16, 3,419 a byte; 26 and 27 for the tail, 4,603 a byte).
- The NMAX loop: label 16 tests 5,552 <= len; 17 takes 5,552 from len and sets n, word 7, to 347; 18 and 19 are the inner
  `do { DO16 } while (--n)`, 9,893 a trip (8,102 + 1,791), during which len does not change; 20 goes back to 16. 3,438,016 for
  5,552 bytes, every time (`cost(len + 5552) - cost(len)` on 256 sampled lengths).

## What stands in the way
1. **Two words.** In the inner loop len is constant and n counts down, so a claim in len cannot pay for a trip, and a claim in n
   cannot say what the exit to label 20 costs. The claim at 18 and 19 is `a + b * len + c * n`.
2. **n is a 32-bit word.** Its decrement is a 32-bit add of 4,294,967,295 and its test a 32-bit equality; `mopA` follows neither.
3. **`while (len--)` exits with len - 1 = 2^64 - 1.** At len = 0 the callee (labels 12 and 28) gets the word 2^64 - 1, and
   `callOk` asks that the offset be at most the interval's low end. The one-word checker refuses both exits under any table (no other word
   of the call is the tracked word plus a constant); the callee's claim does not depend on the word at all.

## The route
1. A twin of `StepsCheck.lean` for two words (`StepsCheck2.lean`). A claim gives two positions, two rates and a box. An abstract
   word is a constant, either tracked word plus a constant, or a test on one of them. New forms: a 32-bit add or subtraction of a
   constant on a tracked word, when the box keeps it inside one window of 2^32, and a 32-bit test of such a word against a
   constant; a callee's word may be a constant (n := 347); a claim whose rate on a word is 0 over the whole range takes any word
   there. Both sides are linear in two words, so the four corners of the box decide (the twin of `line_le`).
   `StepsCheck.lean`, `StepsRun.lean` and `StepsMop.lean` are used as they are.
2. The instance (`S2B/X86AvSteps.lean`): the 31 claims below, accepted by the kernel with adler and len left as variables;
   then `adler32_x86_steps`, by the argument of `crc32_x86_steps` on `adler_x86_reaches`'s run.

## The claims (label: words, a, rates, intervals; from adler_claims.out)
| label | word x, y | a | rate x, y | x in | y in |
|---|---|---|---|---|---|
| 0 | 2, - | 242,644 | 620, 0 | all | - |
| 1, 2, 3, 4, 5, 7 | 5, - | 7,734 · 6,244 · 5,111 · 3,820 · 2,613 · 2,435 | 0, 0 | all | - |
| 6, 8 | 5, - | 242,008 · 240,734 | 620, 0 | all | - |
| 9, 10, 11 | 5, - | 8,935 · 7,557 · 9,408 | 3,419, 0 | [0, 15] · [0, 15] · [0, 14] | - |
| 12, 13, 14 | 5, - | 5,989 · 4,379 · 2,839 | 0, 0 | all | - |
| 15, 16, 17 | 5, - | 239,258 · 237,658 · 231,662 | 620, 0 | all · all · [5,552, 2^64] | - |
| 18, 19 | 5, 7 | 239,477 · 231,375 | 620, 9,893 | all | [1, 347] |
| 20 | 5, - | 239,477 | 620, 0 | all | - |
| 21, 22, 23, 24 | 5, - | 74,907 · 72,946 · 71,087 · 69,041 | 649, 0 | [0, 5,551] (24: [16, 5,551]) | - |
| 25, 26, 27 | 5, - | 9,746 · 7,776 · 10,219 | 4,603, 0 | [0, 15] · [0, 15] · [0, 14] | - |
| 28, 29, 30 | 5, - | 5,616 · 3,501 · 1,213 | 0, 0 | all | - |

## Predictions
| id | prediction |
|---|---|
| NA1 | The twin names no program, takes at most 1,300 lines, and edits no file of a proof; StepsCheck, StepsRun and StepsMop are imported as they are. |
| NA2 | The kernel accepts the 31 claims of the table exactly as written (no `a` raised), with adler and len left as variables, in less than 60 seconds and 8 GB. |
| NA3 | `adler32_x86_steps`: the compiled adler32_z reaches its answer within **242,729 + 620 · len** steps of the x86 model (82 for the main code, 242,644 from label 0, and 3 more at the machine by `s3_refines_n`'s t + 3, as for crc32_z). Its premises are exactly those of `adler_x86_reaches`; it depends on propext, Classical.choice and Quot.sound at most. |
| NA4 | The twin accepts crc32_z's ten claims (`cvT`) with a second word of rate 0 over the whole range: the one-word result is a case of it. |
| NA5 | At the word level, from the printed prices: the exact price is below the bound for every length computed, by 5,190 at the least, and is 0.936 of it at 5,552 bytes and 0.993 at 21,552. Nothing is measured on machine code. |
| NA6 | At most 15 runs of Lean, from bf-1220, to the first green of `adler32_x86_steps`. |

## The controls, named before they are run (the a of the table kept; derived by adler_claims.py)
| id | the change | must fail at |
|---|---|---|
| AX1 | the inner rate 9,893 is 9,892 at labels 18 and 19 | label 19 alone (the inner trip costs 9,893 exactly) |
| AX2 | the rate 620 is 619 at labels 0, 6, 8 and 15 to 20 | labels 16 and 17 alone |
| AX3 | StepsCheck's one-word checker, on the table with word 7 dropped (a + 9,893 · 347 at 18 and 19) | labels 10, 19 and 26 alone: 19 at the inner loop's own call, 10 and 26 at the `while (len--)` exits |
| AX4 | the twin without "a claim with no rate takes any word" | labels 10 and 26 alone |
| AX5 | the twin without the 32-bit forms | label 19 alone |

In Lean each control is a label-by-label evaluation of the checker (`chk` at that label's entry), so that a red names its labels.

## What would show it wrong
- The script's corner rule and the twin's disagree: then NA2 fails with the table as written, or a control fails at other labels.
- `s3_refines_n`'s 3 does not carry over to this program as it did for crc32_z's (NA3's 242,729).
- A premise has to be added to the theorem (NA3).

## Not claimed
A step is one instruction of the Lean model, not a time. The bound says nothing of zlib's library function as clang compiles it, and
nothing is measured on adler32_z's machine code in this row.
