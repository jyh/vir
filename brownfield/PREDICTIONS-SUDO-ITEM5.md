# STATUS-vir row 704, step 1: the fix packet's item 5 for sudo CVE-2021-3156 (D6), MEASURED on two axes: PREDICTIONS

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`. **Pinned before either axis runs.** Nothing here is
a theorem. Step 2 (p1's value on the domain, then item 5 as a corollary, in Lean) gets its own pin after this file is scored.

## The object
- p1 = `object-SUDO/unescape_packed.c` (SUDO_1_9_5p1); p2 = `object-SUDO/unescape_packed_fixed.c` (SUDO_1_9_5p2, the fix its
  maintainers shipped). Their -O0 IR is unchanged since 8c6517a. T is `tools/llvm2s1.py` at this commit, and no edit is made to it here.
- The fix has two parts: the `from[1] != '\0'` test, and two room checks that return NULL.
- Item 5 of the packet (the 11-28 brief): *"the patch changes nothing for inputs that never hit the bug"*. RESULTS-SUMCOPY-SQUARE §3
  measured it for two planted bugs. This is its first measurement on a real CVE and a real fix.

## The domain, DEFINED, not typed (`tools/sudo_item5.py`: `hitsBug`, `in_domain`)
- `hitsBug(arg)` is unesc's own recursion (`sudo_d6_native.unesc`, read from the Lean definitions in row 552), with ONE added
  clause: it is true iff the scan stands on the argument's LAST byte and that byte is a backslash. p1 then escapes the NUL.
- `domain` = no argument hitsBug AND |S| ≤ D (S is the spec's joinS; D is size).
- Every count below is the MODEL's, printed by `python3 -I tools/sudo_item5.py --model` at this commit. None is typed by hand.

## The instrument (`tools/sudo_item5.py`, 383 lines at this pin)
- **MODEL:** a transcription of each C loop over byte lists, with bounds. The first read or write outside a block is a FAULT,
  recorded as its kind, region and offset. **Its p2 equals row 552's spec on all of A: 0 of 40,403 mismatches (`--model`, this pin).**
- **NATIVE:** clang -O0 with ASan. from and user_args are heap blocks of exactly their sizes, user_args pre-filled with 0xAA, one
  forked child per case. F1 poisons a 0-size block (a seat card).
- **T:** `interp` on the `--movechk` terms (row 548's flags), from at cap 0, user_args at cap Lf pre-filled with 0xAA, cells read
  mod 256. D = 0 is not run, because a zero-length region is not a WF L2 store (RESULTS-SUMCOPY-SQUARE Addendum 1).
- **One instrument probe ran before this pin, on ONE hand case** (k = 1, `ab`, D = 1; scratch, not kept). T's NULL is
  `('pair', ('bool', False), ('int', 0))` with cells [97], which is how the tool reads it.

## The populations
- **A** is row 552's population: 40,403 cases at sizes 0, |S|−1, |S| and |S|+1. 10,101 of them have D = 0, so T runs 30,302.
- **B** is each of A's 10,101 distinct inputs with the tail [97, 0] appended to from, at sizes |S| and |S|+4: 20,202 cases.
  This is more of sudo's contiguous memory, as DI4's V2 has. p1 can then read past a NUL into bytes that are inside the block.

## Predictions
| id | prediction |
|---|---|
| IT1 | **THE CLAIM. In the domain, every case is EQ (both finish, equal result and equal cells), on the model and on BOTH axes.** Model: A 16,382 in the domain, all EQ; B 16,382, all EQ. Each domain case has D ≥ \|S\| ≥ 1, so T runs every one. |
| IT2 | **Off the domain in A, every case is FIX (p1 faults, p2 finishes): 24,021.** Of these, 7,640 have a hitsBug argument and 16,381 have \|S\| > D with no bug. A has 0 DIFF, 0 BOTH and 0 BREAK. |
| IT3 | **The fix also changes a VALUE.** In B, 1,801 cases are DIFF (both finish, and they differ), and every one has a hitsBug argument. 2,019 are FIX. So item 5 must be stated on the domain, not as "every input on which p1 does not fault", as with plant R1. |
| IT4 | p2 never faults: 0 ASan reports on p2's runs and 0 stuck T runs of p2; BREAK = 0 on every axis. |
| IT5 | **Each axis reproduces the model CASE BY CASE, with 0 disagreements on each.** Native must match exactly: the result, every cell, and a fault's kind, region and offset. T must match the class and the cells. A fault counts as a fault, because T faults at its probe (DN3). |
| IT6 | **The reds.** `--mutant-fix` turns p2's second room check (the one before the space) into `< 2`, by a once-only replacement. On the model, the domain cases that are not EQ number 8,191 in A and 8,191 in B. The red must FIRE on BOTH axes, and each axis must agree case by case with the mutant's model. `--mutant-domain` sets hitsBug to false everywhere: on the model, 3,820 domain cases in A and 3,820 in B are not EQ, so it FIRES (run at this pin; model only). |
| IT7 | 0 Lean builds. No edit to object-SUDO, T or any Lean file. Scratch goes under `~/bench-dry/vir-row704/` and is not committed. Peak RSS stays under the 2,048 MB cap. One process at a time (one forked child per native case). |

## Amendment A1 (same head, BEFORE any result was read): the instrument only
The first chain (fired at b77dcc3) was stopped by its author 2 min in, while it was still on its first native pass (A, p1), and its
output was never read: stdout was still held by the tool, and the chain log carried only its START line. The cause: each ASan report
spawned `atos` to symbolize its stack (a live `atos -p <child>` was seen), and p1 faults on about 26,000 of the cases. The native
runs now set `ASAN_OPTIONS=detect_leaks=0:symbolize=0`. The report's access line (`READ|WRITE of size N at 0x…`), the only line the
tool classifies, is printed before symbolization, so no class and no offset can change. Every prediction above is unchanged.

## Amendment A2 (same head, BEFORE any result was read): the instrument only
The second chain (at 408988d) was stopped 3.5 min in, still on its first native pass, with its output unread. The cause: ASan's
default on this box aborts after a report, and each abort went through macOS's crash reporter (today's `p1-*.ips` files in the
user's DiagnosticReports were being rewritten during the run). The native runs now also set `abort_on_error=0`, so ASan exits
rc 1 after its report and nothing aborts. One timing probe ran before the census: 200 copies of DI4's V1 (not a population case)
took 1.88 s, every one `('FAULT', 'READ', 'from', 4)`, which is DN3's site. Every prediction above is unchanged.

## What would show this file wrong
A count that `python3 -I tools/sudo_item5.py --model` (with or without a `--mutant-` flag) does not reproduce at this commit,
or a verdict read from one axis only.
