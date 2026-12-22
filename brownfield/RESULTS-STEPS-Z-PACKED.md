# RESULTS-STEPS-Z-PACKED (row 1034; predictions pinned at a9d1f090)

## Part (1): the count of NULs (`Brownfield/ZeroCount.lean`), 2026-12-21
| | predicted | measured | |
|---|---|---|---|
| PZ1 | the six lemmas as the table says, no premise added | as stated: `ZN.le`, `ZN.past_nul`, `ZN.past_byte`, `ZN.learn`, `ZN.store`, `ZN.weaken` | HOLDS |
| PZ2 | green within 3 builds | 2: bf-1344 red (one tactic, `ring`, that these files do not import, at two places), bf-1345 `saltbuild EXIT=0` | HOLDS |
| PZ3 | the three standard axioms at most | nine names printed in bf-1345, each within propext, Classical.choice, Quot.sound | HOLDS |
| PZ4 | two closed counterexamples | `past_byte_needs`: past the last NUL with x kept, no cell is left for the one zero. `learn_needs`: with x = 0 the known cell need not be among the Z | HOLDS |
| PZ5 | not vacuous | `ab_0` (x = 2, Z = 4, nz = 1), and `ab_walk` through the five steps to x = 0, Z = 0 | HOLDS |

**What it is not.** No checker uses ZN yet, and no bound is proved with it. Part (2), nz carried along a path in both soundness proofs, is where the price page
puts the first risk. 2 of the 10 builds of the stop rule are spent.

## The three lemmas that part (2) rests on (Addendum 1, pinned at bdb4e505), 2026-12-21
PZ6 **HOLDS**: `ZN.steps`, `ZN.steps_le` and `ZF.store` as stated, green at the first build (bf-1346), each within the three axioms. 3 of the 10 builds are spent.
PZ7 waits for part (2).

## Part (2): the checker (`Brownfield/StepsCheckZN.lean`, by `probes/steps2/mk_zn.py`; Addendum 2), 2026-12-21
| | predicted | measured | |
|---|---|---|---|
| PZ7 | no fact about the memory beyond part (1)'s lemmas and Addendum 1's three | two more, both small and inside `ZP_call`: the NULs move with the index, and an absent dst meets no cell | **FALSE** as worded |
| PZ8 | a script of counted replacements; `chkLetZ`, `chkZ`, `chkLetZ_sound`, `chkZ_sound` unchanged | the script compares the four texts before and after, and refuses otherwise | HOLDS |
| PZ9 | green within the stop rule's 10 builds | the fourth: bf-1347, `saltbuild EXIT=0` at its first build; again as bf-1352 without four `#print axioms` lines of the old checker | HOLDS |

`chkZ_sound`, `callZ_sound` and `cheap_mainZ` rest on propext, Classical.choice and Quot.sound.

**It can fail.** Three copies with one rule too weak each, the declaration that must fail named before the run: `dropOk` that asks nothing of the callee's x
(bf-1353), Z-TEST that learns any tested cell (bf-1354), Z-KNOWN with the box's high x (bf-1355). Each is EXIT=1 with errors in that one declaration
(`dropOk_sound`; `refineZ_sound`; `zkB_sound`), and `sorryAx` in `chkZ_sound`.

**Runs that show nothing.** bf-1348 (the file before the four lines went, a repeat of bf-1347), and bf-1349 to bf-1351 (`no such file`: run before the copies were written).

**What it is not.** No program has been given to this checker. The claims for the unescape loop, the start, and `unesc_x86j_steps_z` are parts (3) and (4) of the price page.

## Part (3): the unescape loop's claims (`Brownfield/S2B/X86UjStepsZ.lean`, Addendum 3 pinned at 14b558d0), 2026-12-21
PZ10, PZ11, PZ12 and PZ13 **HOLD**, at the first build (bf-1356, 51 s): the kernel accepts the 19 claims (`ujn_labels`), the main code reaches label 0 at a price of
90 with k as x (`ujn_start`), and the controls are as pinned: at rate 19,186 the checker says no, with label 0's a less 1 it refuses label 0 alone, and
with Z-TEST off it says no. `ujn_cheap`, at the word level: a run of the program costs at most 90 + 19,178 + 19,187 Z, where ZP holds of k strings in the Z cells
from the start of `from`. The three standard axioms at most.

**What it is not.** Not yet a theorem about the x86 program, and ZP is still a premise: part (4) must get it from the theorem's own premise, that k strings are packed
in `from`, and say what Z is in their lengths.

## Part (4): the x86 theorem (`X86UjStepsZT.lean`, `ClosedUjStepsZ.lean`; Addendum 4 pinned at 3c295f4a), 2026-12-21
| | predicted | measured | |
|---|---|---|---|
| PZ14 | `ujn_startZP` on the premises of `unesc_x86j_steps`, none added | as stated. It uses `Seg`, the capabilities, the placing and k's equation with the number of ends | HOLDS |
| PZ15 | **19,271 + 19,187 Z** on exactly those premises | `unesc_x86j_steps_z`; the premises compared as text by the script, 1,638 characters, equal | HOLDS |
| PZ16 | the closed call on `unesc_x86j_steps_at`'s arguments, Z = 2 | `unesc_x86j_steps_z_at` (bf-1359): at most 57,645 steps, where the bound in the buffer's length gives 60,495 (from has 2 cells there, so Z is its length; this row said 329,113 until the read's F1) | HOLDS |
| PZ17 | the three standard axioms at most; within 4 builds | propext, Classical.choice, Quot.sound; bf-1357 red (one missing import), bf-1358 and bf-1359 green | HOLDS |

**What it says.** On the premises of row 1017's theorem (at least one argument, a size within user_args, a start state with room for the environment and the stack),
sudo's compiled fixed unescape loop returns within 19,271 + 19,187 Z steps of the x86 model, Z the bytes that its arguments and their NULs occupy.
Row 1017's bound has the same rate in the length of the buffer that holds them, which may be larger.

**Limits.**
- A bound, not the count. Row 1017's page has 65 runs of a word-level Python model at Lf 16, the largest 0.717 of ITS bound; 24 of them end in a fault, which the
  premises exclude. *[Later on 2026-12-21, row 1043: the machine code counted on 980 calls, none above this bound, the largest share 0.7633; RESULTS-S4-SUDO-STEPS.md.]*
- It says when the value is there, and nothing of the bytes that the loop writes.
- Z is the last NUL's index and one more from the start of `from`; the arguments lie back to back from there, by the premise `Seg`.
- The hardened loop only (`uj`), as row 1017. Read by a non-author on 2026-12-21: the last section.

**The row's cost.** 16 logs, bf-1344 to bf-1359: 7 green builds, 2 red ones on the way (a tactic and an import that these files do not have), 3 controls that must be
red, 1 repeat, 3 that ran on files not yet written. The price page said 14 to 24.

## After the non-author read (row 1038; the 314th head, 2026-12-21): the theorem HOLDS as stated; 2 MEDIUM, 4 LOW, all taken
The read compared the premises with `unesc_x86j_steps`'s by its own script (equal; the conclusions differ in the bound alone), checked by another method that the
texts of chkZ, chkLetZ and their soundness proofs are StepsCheckZK's, ran the generators on a copy (7 files byte-equal), and read each red's difference and its log.
- **F1 (MEDIUM), taken.** The closed call's from is 2 cells long, not 16: 16 is user_args' length. The older bound at that call is 60,495, and not 329,113.
- **F2 (MEDIUM), taken.** So in that call Z = Lf and k = 1, and no closed term showed the case that the theorem is for. `ClosedUjStepsZ2.lean` (Addendum 5) does.
- **F3, F4 (LOW), taken.** Two docstrings and two headers kept the older checker's meaning or an older state. Sentences only, through the scripts.
- **F5, F6 (LOW), taken.** "What it says" names its premises; the 65 runs are a model's, and some of them fault.

| | predicted | measured | |
|---|---|---|---|
| PZ18 | a closed call with two arguments packed in a longer from: 57,645, and 329,113 by row 1017's theorem | `unesc_x86j_steps_z_packed_at` and `unesc_x86j_steps_packed_at`: k = 2, Z = 2, Lf = 16; two empty arguments | HOLDS |
| PZ19 | the three standard axioms at most, within 3 builds | propext, Classical.choice, Quot.sound; the first build, bf-1360 (the file in 214s) | HOLDS |
| PZ20 | no declaration changed by the corrections | with comments taken out the four generated files are the texts of d950e056, and they are green again in bf-1360. The three red copies are as they were | HOLDS |

`ClosedUjStepsZ2.lean` and the corrections were read by a non-author the same day (row 1044): they hold. The four generated files came out byte-equal again, and with
comments taken out they are the texts of before the corrections.

**What the new call is not.** Its two arguments are empty. *[The same day, row 1042: a call with "a" and "b" packed in a from of 16 is below.]*

## Closed calls whose strings are not empty (row 1042, Addendum 6; bf-1373 to bf-1375), 2026-12-21
One store and one machine for five programs (`Brownfield/S2B/ClosedPacked.lean`): 16 cells that hold "a", NUL, "b", NUL and 12 times "x", and 4 zero cells beside them. No premise is left in any of the six.

| program | the call | by its bound in the string's length | the buffer's length would give |
|---|---|---|---|
| sudo's fixed loop | "a" and "b" packed, size 4: Z = 4, Lf = 16 | `unesc_packed_z_at`, at most **96,019** | 329,113, `unesc_packed_at`, a theorem at the same call |
| strlcpy | "a", dsize 4: L = 1, Ls = 16 | `strlcpy_packed_z_at`, at most **21,799** | 71,059 |
| c-ares's count, hardened | "a": z = 1, Ln = 16 | `kj_packed_z_at`, at most **5,691** | 34,462 |
| agent A1's count, hardened | the same | `ka1j_packed_z_at`, at most **5,691** | 33,845 |
| c-ares's count, not hardened | the same | `kv_packed_z_at`, at most **5,178** | 31,555 |

| | predicted | measured | |
|---|---|---|---|
| PZ21 | six calls, no premise left, the bounds as pinned | as pinned; the last column's figures but for the first are arithmetic on the older bounds, not theorems at these calls | HOLDS |
| PZ22 | sudo's loop answers that the text fits; each count of "a" is 3 | `packed_values` | HOLDS |
| PZ23 | the three standard axioms at most; within 4 builds; a failure would be at the store or at `packed_values` | the three axioms; the third build; the first failed at two places of notation, `segP` and `packed_values`, and the second at `packed_values` alone | HOLDS but for the place |

**What they are not.** Strings of one byte, in one store. They show that the premises can be met where the buffer is longer than the strings and what lies behind them is not zero.
Read by a non-author the same day (row 1047): the ten figures of the table are the general theorems' formulas at these lengths, recomputed; the store, the machine and the six statements are as said.
