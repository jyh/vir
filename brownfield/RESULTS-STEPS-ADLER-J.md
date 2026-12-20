# RESULTS-STEPS-ADLER-J: how soon adler32_z's hardened term returns, and what hardening costs it (STATUS-vir row 1025)

Scored 2026-12-20 by the 309th vir head against PREDICTIONS-STEPS-ADLER-J.md, pinned at ca758bd1 (07:26:45 -0800) before any line
of the generator or the instance: the pin holds the claims model (adlerj_claims.py, row 996's with six named changes) and its two
outputs; mk_avj_steps.py, the three Lean files it and mk_closed_steps.py write, and the control file K2Mutants.lean came after it.
The checker StepsCheck2K was built before the pin (c559a6da). Every build below is judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `adler_x86j_reaches` (TotalAvj.lean; compared in the two FILES by premises_same.py's
`adler-j` pair: EQUAL, 1,528 characters; its near-miss control, the value theorem `adler_x86j`, DIFFERS, 1,415), zlib's adler32_z,
compiled from T's `--cap-var --poison-join` term, reaches within **242,729 + 677 · len** steps of the x86 model a state that holds
the Adler-32 of its buffer as its answer (`adler32_x86j_steps`, Brownfield/S2B/X86AvjSteps.lean:67, bf-1302, first build). With row
996's `adler32_x86_steps` (242,729 + 620 · len, the plain term of the same function), the two proved constants differ by exactly
**0 + 57 · len**: 57 steps of the step price for each byte the program loads and tests (*a difference of two upper bounds whose
premises differ: the hardened one also takes `hbyte` and 413 words and 2 frames of room; the read's F1*). Axioms: propext, Classical.choice, Quot.sound. The code is T's
reading of clang -O0's output, and T and clang are trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `NS2K.chkK2_sound`, `NS2K.cheap_mainK2` | StepsCheck2's two-word checker with StepsCheckK's let-blocks and FAULT leaves is sound (StepsCheck2K.lean, written by mk_2k.py from the two texts) | bf-1300, bf-1301, three axioms |
| `av_labelsK2` | the new checker accepts row 996's 31 claims on the plain term (K2Baseline.lean) | bf-1300, bf-1301, [propext] |
| `avj_labels`, `avj_start` | StepsCheck2K accepts the 31 claims on the hardened term; the main code reaches label 0 at 82 with len in word 2 | bf-1302, [propext] |
| `avj_cheap` | every run of the word program costs at most 242,726 + 677 · len | bf-1302; its axioms not printed: at most the three of `adler32_x86j_steps`, which uses it (*the read's F3*) |
| `adler32_x86j_steps` | the line above | bf-1302, three axioms |
| `avj_ax1`, `avj_ax2`, `avj_ax4`, `avj_ax5`, `avj_ax6` | the pinned controls, each `refused… =` the model's list | bf-1303, by the kernel |
| `adler32_x86j_steps_at` | the theorem at closed arguments (ClosedAvjSteps.lean, mk_closed_steps.py's new `adler-j` mode from ClosedAvj.lean) | bf-1304, three axioms |
| `avj_ax7`, `avj_ax7_m1`, `avj_ax7_m3` | a control named after the pin, before it ran (below) | bf-1305, by the kernel |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| NJ1 | the 31 claims accepted as written at the first build; StepsCheck2K not edited | **HOLDS** | bf-1302 EXIT=0, 0 errors both orders; `git diff c559a6da` of StepsCheck2K, StepsCheck2 and StepsCheckK: empty |
| NJ2 | `start2` = `some (82, 0, ofInt len, ofInt len)` | **HOLDS** | `avj_start`, bf-1302 |
| NJ3 | within 242,729 + 677 · len, on exactly the reaches theorem's premises | **HOLDS** | `adler32_x86j_steps` (X86AvjSteps.lean:87 states the bound), bf-1302; premises_same.py `adler-j`: EQUAL, the near miss DIFFERS |
| NJ4 | the three axioms for the top theorem and the closed call | **HOLDS** | bf-1302, bf-1304 (`#print axioms` lines of the targets' own declarations) |
| NJ5 | the closed call green | **HOLDS** | bf-1304 EXIT=0 |
| NJ6 | at most 4 builds from the pin to the closed call | **HOLDS** | 3: bf-1302, bf-1303, bf-1304 |
| NJ7 | AJX1 [19], AJX2 [16, 17], AJX4 [10, 26], AJX5 [19], AJX6 [1, 11, 18, 24, 27] | **HOLDS** | X86AvjStepsCtl.lean:41-59, bf-1303 EXIT=0, each by the kernel |
| NJ8 | the hardened bound exceeds the plain one by exactly 0 + 57 · len | **HOLDS, as arithmetic on the two statements** | 242,729 - 242,729 = 0 and 677 - 620 = 57 (X86AvSteps.lean:86, X86AvjSteps.lean:87); see the limits for what the difference is not |
| NJ9 | at the word level no exact price over the bound; 0.9414 at 5,552 bytes, 0.9936 at 21,552 | **HOLDS** | adlerj_claims.out (5,841 lengths, the largest difference -5,190 at len 5,551) |

9 of 9 hold.

## A control named after the pin, before it ran: AJX7 and two mutants of the checker
The pinned controls change rates and rules; none of them shows that the new arms of the checker are reached. AJX7 lowers label 18's
a by one: label 18's one call path runs through 16 let-blocks, so its price reaches the claim only through `chkLet2` handing each
let-block's words on to the continuation. The model (a script of the seat's kit, with adlerj_claims.py's own functions) gives [18].
K2Mutants.lean (written by probes/steps2/mk_k2_mutants.py) evaluates it on StepsCheck2K and on two copies of its definitions with
one change each, both of the kind that accepts too much:

| | the checker | AJX7 refused | |
|---|---|---|---|
| `avj_ax7` | StepsCheck2K | [18] | as the model |
| `avj_ax7_m1` | M1: a let-block's `ret` does not hand on to its continuation | [] | the control reaches the hand-on |
| `avj_ax7_m3` | M3: chkK2 takes a let-block without checking its first part | [] | the control reaches the letE arm |

bf-1305 EXIT=0, 0 errors: all three as named.

## The route, in builds
Seven for the row against the price's 6 to 11: the printer bf-1299 (0.25 GB), the checker and its baseline bf-1300 and bf-1301
(the second after a header line only), the instance, controls and closed call bf-1302 to bf-1304 (0.97, 1.06, 0.24 GB), the mutant
control bf-1305 (1.00 GB), by footprint_guard_all. Every one green at its first try. The checker was written by a script from the two
texts and compiled at its first build; the claims model was made by a script and reproduced row 996's output byte for byte on the
plain report before it was run on the hardened one.

## Limits
- NJ8's difference is between two statements whose premises differ: only the hardened one takes `hbyte` (every cell of the buffer
  a byte), and the hardened code needs more room (413 words of ENV and 2 frames against 240 and 1: `avj_roomy`, `av_roomy`). Both
  bounds are upper bounds; their difference is a difference of bounds, not of two measured runs. Here every loop's rate rises by the
  same 57 per byte (677 - 620, 706 - 649, 3,476 - 3,419, 4,660 - 4,603), so no cycle pays more or less than the others.
- The start is the same (242,644 at label 0) because the path that sets label 0's least a pays 57 for each byte it tests, and the rate
  pays it; labels 1, 11 and 27 (each tests one byte) cost 57 more, and label 19 912 less (row 996's 231,375 against 230,463), since
  its claim's inner rate rises by 912 while label 18's a stays.
- No control reaches `chkLet2`'s FAULT arm at all (*widened after the read's F5*): not the `negIdx2` short-circuit, not the false
  side of a let-block's byte test, not the FAULT leaf's price check. On this term every FAULT path is cheaper than its label's call
  path, so a mutant `negIdx2 := false`, or one that dropped the ite's false branch, would leave AJX1 to AJX7 as they are. Nor are
  `chkLet2`'s non-FAULT load, store and nested `letE (ret …)` arms exercised: inside these let-blocks there are only operations, one
  test, a return and the load at -1. All these arms are kernel-checked (`chkLet2_sound`); this is a gap in reach, not in proof.
  (*Row 1027, RESULTS-K2-FAULT: on a synthetic term whose FAULT path is the costly one, each of the three pieces decides a verdict
  and a mutant of each moves it as predicted; on adler32_z's term the gap stands.*)
- Dropping StepsCheckK's `ldRef` and `zi` only loses what a load would teach the box inside a let-block (StepsCheck2's own load arm
  keeps the box too); no adler claim needs either. (*This said "it knows less than K does, never more", false as a comparison of the
  two checkers: StepsCheck2K has two words, the 32-bit forms and "rate 0 takes any word", which K has not; the read's F4.*)
- Nothing is measured on machine code; a step is one instruction of the Lean model.

## The non-author read
A fresh subagent, briefed cold, read 8d03a455..1c603595 (16 min): **HOLDS WITH CORRECTIONS**, nine findings, all LOW or NOTE, none
on a proof or the bound. It re-ran mk_2k.py, the census, the claims model on both terms, the generators and the AJX7 model, each
byte-equal to the committed output; its own rename diff of StepsCheck2K against K found only the two `ldRef` drops; the seven logs
EXIT=0 with 0 errors both ways and their source hashes match the commits. Taken: F1, F3, F4, F5 above; F2: the plain-report control
of PREDICTIONS-STEPS-ADLER-J (its "controls on the model") can fail only on Y1 (the reader) and Y4 (the rates), not on Y2 or Y3,
which the plain report never meets; Y3 is tested on the hardened term by NJ1 and by AJX7's tightness at label 18, Y2 by nothing, since
no FAULT path binds. F6: mk_2k.py's docstring said every replacement count is checked, but its name map is applied uncounted,
guarded by the leftover-name check (reworded; the one trace is a trailing space at StepsCheck2K.lean:140, kept, since the built file
is byte-equal to the script's output). F7: the census's C1 plants are not in the tree and C1 prints DIFFERENCES without a nonzero
exit (the reader re-planted and it went red). F8: PRICE-STEPS-ADLER-J's 35 let-blocks are distinct; the census prints 36 because label
1's two paths share one. F9: the conclusion is the reaches theorem's plus the bound by a text diff, not by a corollary.
