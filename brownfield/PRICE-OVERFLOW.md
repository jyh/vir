# PRICE-OVERFLOW: what the code WITHOUT bounds checks writes behind a buffer that is too short, for every input and not for one call (row 1107)

Written 2026-12-22 by the 338th vir head. A reading of the files named below; **no Lean was run** for the price, and nothing here is proved. (Part 0 was run later the same day, and its answer is yes: the last section.)

**The question.** `cve_2016_5180_pair` and `cve_2021_3156_pair` (rows 1104 and 1106) are each about one closed call, which the kernel runs. Is there a theorem for every input that does not fit, and what does it cost?

## The way that the reading found
The queue's row had in mind to compare two runs in the source, as `fault_renamed` does. There is a shorter way, one level down.

**The code without checks does not look at a length.** In the word machine (`../compiler/VIRC/Word.lean`) a pointer is two words, an address and a length. The length is read in one place, the test of `load` and `store`, and the code without checks does not have that test. So take the machine with a buffer of Lu cells, and beside it the same machine with one word changed, the length: Lu' cells, enough for all that is written. The cells from Lu to Lu' are the caller's own, live, behind the buffer.
- The second machine's call is an ordinary call of the older theorem: `wvc_done` (`Brownfield/S2B/X86EvChk.lean`) says for every name what the run on a buffer that is long enough leaves, cell by cell; `p1_ran` (`Brownfield/S2B/RanUp.lean`) does so for sudo's packed loop.
- The first machine goes with it step by step, and only words that are lengths differ. So it ends as the second does, **with all of the text written, the part from Lu on in the caller's cells.**

That would say, for every name of the older theorem's domain whose bytes do not fit: a normal return, and the byte number i of `enc` in cell i, inside of the buffer and behind it. And the same for sudo's packed loop, where a text exists that would fit a longer buffer.

## What has to be built
| part | what | how it is known | Lean runs |
|---|---|---|---|
| 0 | a Boolean reading `lenOk` of the word code: which slots of the environment hold a length, and that no index, value, condition, tag or operand of a primitive takes one | `Rising.lean` has such a reading of the source's code (`ckP`), with a shape for each function's argument; the word code has eight forms and its operands eight | 1, by `#eval` on both programs. **It comes first: if a length does reach a value, the way is closed** |
| 1 | `step_len`: `stepU` from a state goes with `stepW` from its twin, whose lengths differ, as long as the twin does not fault; and the run | the shape of `step_ren` / `run_ren` (`Rename.lean`, 484 lines; row 1094 took 6 runs with everything) | 3 to 5 |
| 2 | the x86 code goes along with `stepU` for a run of any length: `sim_loadU`, `sim_storeU` and `sim_step` with the premises of each step from the twin's run | `stepOk_of` (`../s3/S3/Need3.lean`) gives them for a run of the compiler's; they speak of words that are equal in both | 2 to 3 |
| 3 | the c-ares writer in raw cells, a closed call from it that agrees with a run of `s4/`, the reds | `RanBehind.lean`, `RanUcFull.lean` | 3 to 4 |
| 4 | sudo's packed loop, by the same parts 1 and 2 | as part 3 | 2 to 3 |

**9 to 13 runs for the writer, 11 to 16 with sudo's loop.** A stop after part 0 if it says no, and at 6 runs if part 1 does not stand.

## What it would not say
- **The name right behind the buffer,** the place where the cut-out c-ares writer's overflow reaches the name (in the library the allocation goes on there: `RESULTS-CARES-HARM.md`, row 1105), stays outside: there the cells behind the buffer are the name, and the twin's call has two regions on one place. The run reads the name while it writes. Where the room is short by one cell, as 1.11.0 computes it, only the last byte falls on the name, and by then the name has been read; to say that asks for the last block of the code by hand. Not priced. `wvu_closed_behind` has one call of it.
- An input on which the loop reads behind `from` (sudo, the call of row 1106) is outside too, unless those cells are taken into `from`, as the inputs of `s4/` have them.
- A cell behind the buffer that is not live. The theorem would ask that enough of them are.

## Recommendation
Worth its price after the landing (row 1015) and the read of rows 1104 and 1106 (row 1105), and part 0 at any time. The two closed calls show that the harm happens; this would show on which inputs, and that it is always the program's own text. It is also the first theorem of this layer in which the checks' absence is the subject for every input.

## Part 0, pinned (row 1108, 2026-12-22, by the 339th vir head, before its run)
`attempts/LenOk.lean` reads the word code of both programs. Each word of an environment has a shape: it may be a length, it is a known constant, or it is any other word. A length may be moved, passed, returned and packed in a sum; it is refused as an operand of arithmetic, of `bnot` or of a layer operator, as an index, a stored value, an address, a condition, a tag or a label. What each label is called with, and what it gives, is joined until nothing changes.

| id | prediction |
|---|---|
| LN1 | YES for the c-ares writer, with the buffer's length marked, and with both. |
| LN2 | YES for sudo's packed loop, the same two ways. |
| LN3 | NO for each of three controls: a code that adds 1 to a length, a code that stores one, and the writer with the buffer's ADDRESS taken for a length. |

**LN4, added after bf-1500 (YES four times, NO three times) and before the next run:** the reading leaves a branch out when a tag is known, and what stands behind a call as long as the call gives nothing. So a YES may be about a part of the code. The last pass reads every load, store and operator that stands in the code: 78 of 78 for the writer, 46 of 46 for the loop.

**Why YES is expected:** the typed language has no operator that takes a pointer apart, so a compiled program has no way to name the second word alone. **What would show it wrong:** a sum whose two sides have a pointer and a number in one place; the reading joins them, so it could refuse a program that is right. Then the reading has to be made finer, once.
**One Lean run;** two if the file does not elaborate at first.

### The answer (bf-1500 and bf-1502, both `saltbuild EXIT=0`)
| id | verdict | measured |
|---|---|---|
| LN1 | **HOLDS** | the c-ares writer: YES, both ways, after 3 passes; one label, called with a length; its result has none |
| LN2 | **HOLDS** | sudo's packed loop: YES, both ways, after 2 passes; the same |
| LN3 | **HOLDS** | NO three times, each for the reason that its name gives |
| LN4 | **HOLDS** | 78 of 78 and 46 of 46 loads, stores and operators read |

So the way of this page is open, and part 1 can be begun. (Parts 1 and 2 are done since the same day, in one build where 5 to 8 runs were priced: `RESULTS-OVERFLOW.md`; and part 3, the c-ares writer: `RESULTS-CARES-SHORT.md`; and part 4, sudo's packed loop, in one build where 2 to 3 were priced: `RESULTS-SUDO-SHORT.md`.) Two runs, the second for LN4, which had not been thought of before the first. It is a reading by `#eval` and no theorem: part 1 has to prove that `lenOk` means what it is read for. (*Row 1110, a non-author read:* it did not have to in the end. The kernel's reading in `Brownfield/S2B/LenSigs.lean` uses `shC` of `LenBlind.lean`, which `step_tw` proves sound, which reads both branches always, and which takes the signature as given; so a YES of `lenOk` carries no weight any more.)
