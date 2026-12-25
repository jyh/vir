# RESULTS-STEPS-CRC32-J: how soon crc32_z's hardened term returns, and what hardening costs it (STATUS-vir row 1026)

Scored 2026-12-20 by the 309th vir head against PREDICTIONS-STEPS-CRC32-J.md, pinned at 3d19a6e4 (07:45:00 -0800) before any line
of the generator or the instance: the pin holds the claims model (crcj_claims.py) and its two outputs; mk_cvj_steps.py and the three
Lean files it and mk_closed_steps.py write came after it. The checker is row 1025's StepsCheck2K (c559a6da). Every build below is
judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `crc32_x86j_reaches` (TotalCvj.lean; the generator copies them from that file, and
premises_same.py's `crc-j` pair compares the two files: EQUAL, 1,596 characters; its near miss, the value theorem `crc32_x86j`,
DIFFERS, 1,487), zlib's crc32_z, compiled from T's `--cap-var --poison-join` term, reaches within **22,247 + 996 · len** steps of
the x86 model (len read as `(BitVec.ofInt 64 len).toNat`, as row 992; the read's F8) a state that holds the CRC-32 of its buffer
as its answer (`crc32_x86j_steps`, Brownfield/S2B/X86CvjSteps.lean:62,
bf-1308, first build). With row 992's `crc32_x86_steps` (22,247 + 939 · len, the plain term), the two proved constants differ by
exactly **0 + 57 · len** (a difference of two upper bounds whose premises differ: the hardened one also takes `hbyte` and 392 words
and 2 frames of room; as row 1025's read's F1 asked of its page). Axioms: propext, Classical.choice, Quot.sound. T and clang are
trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `cvj_labels`, `cvj_start` | StepsCheck2K accepts the 10 claims (one word, the second free); the main code reaches label 0 at 82 with len in word 2 | bf-1308, [propext] |
| `cvj_cheap` | every run of the word program costs at most 22,244 + 996 · len | bf-1308; its axioms not printed: at most the three of `crc32_x86j_steps`, which uses it |
| `crc32_x86j_steps` | the line above | bf-1308, three axioms |
| `cvj_cx1`, `cvj_cx2`, `cvj_cx6` | the pinned controls, each `refused… =` the model's list | bf-1309, by the kernel |
| `crc32_x86j_steps_at` | the theorem at closed arguments (ClosedCvjSteps.lean, mk_closed_steps.py's new `crc-j` mode from ClosedCvj.lean) | bf-1310, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| NC1 | the 10 claims accepted as written at the first build; StepsCheck2K not edited | **HOLDS** | bf-1308 EXIT=0, 0 errors both orders; `git diff c559a6da -- Brownfield/StepsCheck2K.lean`: empty |
| NC2 | `start2` = `some (82, 0, ofInt len, ofInt len)` | **HOLDS** | `cvj_start`, bf-1308 |
| NC3 | within 22,247 + 996 · len, on exactly the reaches theorem's premises | **HOLDS** | X86CvjSteps.lean:80 states the bound, bf-1308; premises_same.py `crc-j`: EQUAL, the near miss DIFFERS |
| NC4 | the three axioms for the top theorem and the closed call | **HOLDS** | bf-1308, bf-1310 |
| NC5 | the closed call green | **HOLDS** | bf-1310 EXIT=0 |
| NC6 | at most 4 builds from the pin to the closed call | **HOLDS** | 3: bf-1308, bf-1309, bf-1310 |
| NC7 | CJX1 [3, 4], CJX2 [7], CJX6 [4, 7] | **HOLDS** | X86CvjStepsCtl.lean:24-36, bf-1309 EXIT=0 |
| NC8 | the hardened bound exceeds row 992's by exactly 0 + 57 · len | **HOLDS, as arithmetic on the two statements** | 22,247 - 22,247 = 0, 996 - 939 = 57 (X86CvSteps.lean:73, X86CvjSteps.lean:80); the premises differ (below) |
| NC9 | at the word level no exact price over the bound; 0.9710 at 512 bytes, 0.9751 at 600 | **HOLDS** | crcj_claims.out (601 lengths, the largest difference 0) |

9 of 9 hold.

## The route, in builds
Five for the row: the printer bf-1306 (refused: the generated `open` named a namespace crc32_z's terms are not in; the script was
corrected and the file regenerated) and bf-1307 (0.22 GB); the instance, controls and closed call bf-1308 to bf-1310 (0.55, 0.48,
3.19 GB), each green at its first try.

## Limits
- NC8 is between two statements whose premises differ: only the hardened one takes `hbyte`, and its room is 392 words of ENV and
  2 frames against 258 and 1 (`cvj_roomy`). Both are upper bounds. Each loop's rate rises by the same 57 per byte (996 - 939,
  3,203 - 3,146); every a is unchanged.
- The control that shows StepsCheck2K's new arms are reached under mutants (label 18's a one less, refused, and accepted under two
  mutants of the checker) is row 1025's, on adler32_z. This row's own CJX1 (its red at label 4) and CJX2 (at label 7) also come from
  the call checked inside a let-block's continuation, so they reach the hand-on too (*the read's F3; this line credited only CJX6*).
- No control tests that the a's are LEAST (label 0's 22,162 sets the bound's 22,247): that rests on the claims model, and so does
  NC9's "the bound is reached" (the read's F4). NC9's ratios are against the word program's bound, not the theorem's (+3).
- The free-second-word form and the 32-bit forms are on (`cvjP2`'s two flags) but decide nothing here, and no control turns them off
  (the read's F5). The controls' own axioms are not printed (`by by_kernel` evaluations; F6).
- What the plain-model control can fail on (the read's F2, row 1025's F2 asked of this row too): the words and boxes of the design are
  copied from row 992's by construction, and the plain report has no let-block, FAULT path or byte test, so it tests the imported
  reader, the exact prices, the corner rule and fixpoint, and the rates read from the cycles; the let-block rule (Y5) and the FAULT
  leaf (Y2) are tested only on the hardened term (NC1, CJX6).
- No control reaches `chkLet2`'s FAULT arm at all (the `negIdx2` short-circuit, the byte test's false side, the FAULT leaf's price
  check), nor its non-FAULT load, store and nested `letE (ret …)` arms: as row 1025 (its read's F5), every FAULT path is cheaper than
  its label's call path. These arms are kernel-checked; the gap is in reach, not in proof. (*Row 1027, RESULTS-K2-FAULT: on a
  synthetic term whose FAULT path is the costly one, each of the three pieces decides a verdict and a mutant of each moves it as
  predicted; on crc32_z's term the gap stands.*)
- One more `--poison-join` function priced: adler32_z, c-ares's count and crc32_z each pay 57 steps of the step price per byte
  tested, each a difference of upper bounds over different premises (`hbyte`, the room; the read's F1).
- The route: PRICE-STEPS-CRC32-J planned the generator from mk_av(j)_steps.py; mk_cvj_steps.py was written new instead (the table and
  controls read from crcj_claims.out, the statement copied from TotalCvj.lean, the proof from X86CvSteps.lean by a counted map).
  Its docstring's "Nothing is typed" is too wide: the `+ 3`, the `Par2` literal, the 4 entry words and the header's sentences are
  typed; each but the `+ 3` is checked by the kernel, and the `+ 3` is `s3_refines_n`'s (the read's F7).

## The non-author read
A fresh subagent, briefed cold, read 1c603595..f24d92d3 (14 min): **HOLDS WITH CORRECTIONS**, nine findings, all LOW or NOTE, none on
a proof or the bound. It diffed the statement against `crc32_x86j_reaches` by tokens (premises equal, the conclusion the bound
added), the proof against row 992's (only the counted renames and `hbyte`), checked every claim against `Ent2.free` and `start2` with
px = py, re-planted the plain-model comparison (it reds), and regenerated every output byte for byte; the header hashes match the
commits. Taken: F1-F8 above; F9: PRICE's "cvT states the loop prices" (it states the rates; the header comment the prices),
corrected there; the control line pin (24-36); the kit's census script carries a no-op replacement entry (outside the tree).
