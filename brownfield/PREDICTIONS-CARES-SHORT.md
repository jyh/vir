# PREDICTIONS-CARES-SHORT: what the name writer of c-ares 1.11.0, compiled WITHOUT bounds checks, writes when its buffer is too short, for every name (row 1112; part 3 of PRICE-OVERFLOW.md)

Pinned 2026-12-22 by the 340th vir head, before the first build and the first run of what it speaks of. The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180), cut out of its function; nothing here goes beyond the function and its two buffers.

**The question.** `cve_2016_5180_pair` is one closed call. `blind_x86` (`RESULTS-OVERFLOW.md`) says that the code without checks runs a call with a buffer that is too short as it runs the call with one that is long enough, where the cells behind the buffer are the caller's own; no call has been put through it yet. The older theorems say what the call with a long buffer writes, for every name. Together: what is written behind a short buffer, for every name.

| id | prediction |
|---|---|
| SY1 | `Brownfield/S2B/ShortCall.lean`, which names no program: `compile_x86_short`, from a run of the source with the longer lengths to the x86 code without checks, called with the shorter ones. The premises of `blind_x86` on the longer run come from the compiler's older theorems (`StepOk`, no fault, no overflow) or are asked (room). |
| SY2 | `Brownfield/S2B/CaresShort.lean`: `wvu_ran`, for every name without a NUL of fewer than 2^20 - 1 bytes and every size of buffer from 1 to 2^20 cells, in raw cells, at the addresses of `s4/`: a normal return, ALWAYS; the answer is the number of the bytes, or 4294967295 where the name is refused; all of the bytes of `enc` stand from the buffer's start on, behind its end too; the other cells, the name among them, are as they were. No premise that the bytes fit, or that they do not. |
| SY3 | `wv_overflow_pair`: on one machine, for every name whose bytes do not fit: without checks a normal return and the rest of the bytes in the caller's cells behind the buffer; with checks FAULT, and these cells as they were. |
| SY4 | `wvu_closed_short`: `\.` in ONE cell, two bytes behind the buffer, 46 and 0, where a pattern stood; the status cell held a pattern too. The premises of `blind_x86` hold together on it, for two lengths that differ, 1 and 3. |
| SY5 | Green in at most four builds, on propext, Classical.choice and Quot.sound at most, no heartbeat limit raised. |
| SY6 | Reds, in one file, `attempts/CaresShortReds.lean`, each line written there before the run: a run that ends in a fault said to have met none; the buffer's address taken for a length; the cell behind the buffer said to hold its pattern still. |
| SY7 | `s4/cares_short.py`: the bytes of `s4/image/cares-plain` end as `wvu_ran` says on 29,820 of 29,820 calls, 20,244 of them with a buffer that is too short; `cares-chk` ends in FAULT on these 20,244 with nothing changed at or behind the buffer's end. Its two controls pass on none. |
| SY8 | No Lean file that was there is edited. |

**Price:** 3 to 5 Lean runs, the reds counted as one; a stop at 7.
**What would show it wrong:** a premise of the longer run that the older theorems do not give for the unchecked program; a name for which the number of bytes passes 2^20 (the bytes are at most two more than the name's; that is a lemma, `enc_le2`); a call of the image that ends otherwise.
**What it will not say:** anything of a name that lies right behind the buffer, where the bytes would fall on it (one closed call of that is `wvu_closed_behind`); of the whole of `ares_create_query`, in which the name's bytes are the front of a longer allocation (`RESULTS-CARES-HARM.md`); or of an overflow that reaches the program's own stack: the cells behind the buffer are the caller's, apart from it.

## Addendum 1 (2026-12-22, the 341st vir head, row 1114: the non-author read of row 1112): three more, pinned before their first build

The read found no false theorem. It found that `wv_overflow_pair` says less of the return than `wvu_ran` does, and that it has no closed call of its own. `Brownfield/S2B/CaresShort.lean` is edited for that (SY8 was a prediction for row 1112's own work, and held there).

| id | prediction |
|---|---|
| SY9 | `wv_overflow_pair` with "comes back" said in both halves as `wvu_ran` says it (not stopped, at the caller's address, the stack pointer above the return address), and a new closed call of it, `wv_closed_pair`, on the machine `cpuE`: without checks the status 0 and the two cells behind the buffer 46 and 0; with checks the status 1 and the two cells their pattern. Green in at most two builds, on propext, Classical.choice and Quot.sound at most, no heartbeat limit named. |
| SY10 | `attempts/CaresShortReds.lean` with a fourth mutant, R4: the unchecked run of the pair said to be back with the stack pointer of the START. `saltbuild EXIT=1`, four errors, at the lines 15, 33, 46 and 59; the new one a type mismatch; none a timeout. |
| SY11 | The statement of `wvu_ran` does not change: its lines 130 to 139 are byte for byte those of ea59a1e4 (sha256 begins 9239d2e39e40a277, both sides, before the build). Its docstring does. |

**Price:** two Lean runs, a stop at four.
**What would show it wrong:** `wvc_ran` or `wvu_ran` not giving the stack pointer where the pair now asks for it; a `decide` on the pattern cells of the checked run that does not end.
