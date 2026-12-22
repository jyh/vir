# PREDICTIONS-SUDO-HARM: what the UNCHECKED loop of CVE-2021-3156 writes behind its buffer, as a theorem at the machine, on one closed call (row 1106)

Pinned 2026-12-22 by the 338th vir head, after a trace (bf-1496) and before the first build of the theorem. The loop is sudo 1.9.5p1's, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**The question.** `s4/RESULTS-S4-SUDO.md` says that on 324 of 371 inputs with the bug no theorem speaks of the program without checks. Row 1104 did the like for the name writer of c-ares on one call, by the compiler's word machine without bounds (`runU_sim`, which names no program). Does the same way work for sudo's loop, and does the theorem show what the CVE is about: bytes that the caller did not size the buffer for, taken from behind the arguments, written behind the buffer?

**The call.** The arguments `\` and `a`, packed with their NULs in the four cells of `from`; right behind them `bc` and its NUL, as the environment stands behind the arguments; `user_args` of four cells, which is what sudo's caller computes for them; two cells behind it that hold 0x77. All thirteen cells are live in the layout.

**What the trace says** (the end was worked out by hand and written into `attempts/SudoHarmTrace.lean` before the run, and it came out so): 16 accesses are out of their buffer, ten loads behind `from`, three loads and three stores behind `user_args`; the word machine ends at step 391 with 0, 97, 32, 98 in `user_args` and 99 and 0 behind it. A print and no theorem.

| id | prediction |
|---|---|
| SH1 | `Brownfield/S2B/SudoHarm.lean`, `p1_closed_behind`, on a machine `cpuS`, for the plain program (`S2BRan.PR`, the one that `p1_ran` is about): a normal return, `user_args` with 0, 97, 32, 98, and the two cells behind it 99 and 0 where they were 0x77. No premise left. On propext, Classical.choice and Quot.sound at most. |
| SH2 | In the same file `cve_2021_3156_pair`: the checked program (`S2BRanC.PR`) on the same machine ends in FAULT and the two cells hold 0x77, by `p1c_ran_full`; both side by side. |
| SH3 | Green in at most three builds, each under 16 GB and ten minutes. `UncheckedStore.lean` and `UncheckedRun.lean` are used as they are, and no Lean file that was there is edited. |
| SH4 | Reds, in one file, each line written there before the run: the first cell behind said to be 0x77 still; the word machine whose STORE asks for its bound again; the test without the last of the thirteen cells, so that the run gives nothing where a store goes there. Three errors, none a timeout. |

**Price:** 3 to 6 Lean runs with the trace; a stop at 9.

**What would show it wrong:** a cell that `roomS` calls live and the layout does not (`roomS_ok` is proved against it); a program that is not `S2BRan.PR`.
**What it will not say:** anything of other arguments (one closed call); that sudo's own code does this, which starts each argument at its own pointer, while this layer's loop walks its strings packed in one buffer; or what becomes of the bytes behind the buffer.

## Addendum 1 (row 1109, 2026-12-22, by the 339th vir head, before the first build of what it speaks of)
**Where it comes from.** Row 1105's read: the call above is one of those on which sudo's own loop header does something else than the packed loop. `s4/harm_in_c.py` (HC2) has the two leave the same cells on all 134 inputs of `s4/` on which only the LAST argument ends in an unescaped backslash. So with the arguments the other way round, `a` and `\`, with `bc` behind them, the bytes of the theorem are the ones that sudo's own header writes too: 97, 32, 0, 98 in `user_args`, and 99 and 0 behind it (HC3: both headers in C, and the bytes of `s4/image/sudo-orig`).
And on `cpuS` nobody has written the cell of the status before the call, so that a 0 there does not show a write. The new machine has a pattern in it.

| id | prediction |
|---|---|
| SH5 | `Brownfield/S2B/SudoHarmLast.lean`, `p1_closed_last`, on a machine `cpuL`: a normal return, `user_args` with 97, 32, 0, 98, and the two cells behind it 99 and 0 where they were 0x77. The text is SudoHarm.lean's by a script. No premise left; on propext, Classical.choice and Quot.sound at most. |
| SH6 | In the same file `cve_2021_3156_pair_last`: before the call the status cell holds the pattern and the two cells 0x77; without checks 0, and 99 and 0; with checks FAULT, and 0x77 in both. |
| SH7 | Green in at most two builds; what is new in it under 2 GB. `CaresHarm.lean` is built once more in the same run: two of its comments change, by row 1105's read, and no statement. |
| SH8 | Reds, in one file, each line written there before the run: the first cell behind said to be 0x77 still; `bd` in the place of `bc` behind the arguments, with the end of `bc`; the status cell said to hold its pattern still. Three errors, none a timeout. |

**Price:** 2 to 4 Lean runs; a stop at 6.
**What it will not say:** anything of other arguments; and that sudo's own header writes these bytes is a test in C and no theorem.
