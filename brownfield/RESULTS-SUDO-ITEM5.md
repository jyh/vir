# STATUS-vir row 704, step 1: the fix packet's item 5 for sudo CVE-2021-3156 (D6), MEASURED on two axes: RESULTS

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`, against PREDICTIONS-SUDO-ITEM5.
- The pin is b77dcc3. Two amendments to the instrument only followed, both before any result was read: 408988d (A1, ASan
  `symbolize=0`) and 80a9299 (A2, `abort_on_error=0`). Each stopped chain's output was never read.
- One chain ran at 80a9299, 02:08:45 to 02:28:09: the main run, then `--mutant-fix`.
- Its two outputs are `logs/sudo704-item5.log` and `logs/sudo704-item5-mutfix.log`, byte copies of the scratch logs. Both
  read `VERDICT: ALL HOLD`, and the chain exited rc 0.

## The result
**On every case in the domain, the vulnerable p1 and the fixed p2 finish with the same result and the same user_args, on both
axes.** That is 32,764 cases on the native axis and 32,764 on T's. The domain is DEFINED, not typed: no argument hits the bug
(unesc's recursion plus one clause), and |S| ≤ D. **Off the domain, the fix changes behaviour in TWO ways.**
- It turns a fault into a value: 24,021 cases in A and 2,019 in B.
- It changes a VALUE that p1 returned without faulting: 1,801 cases in B, every one hitting the bug. When from carries more
  memory after the last argument, p1 reads past a lone trailing backslash's NUL into that memory, copies it, and returns.

So item 5 must be stated on the domain, not as "every input on which p1 does not fault". This is plant R1's lesson (RESULTS-SUMCOPY-SQUARE
§3), seen again on a real CVE.

## Scores
| id | measured | verdict |
|---|---|---|
| IT1 | Domain cases not EQ: A 0 of 16,382, B 0 of 16,382, on the model, the native axis and T's axis alike. T ran every domain case (each has D ≥ \|S\| ≥ 1). | **HOLDS** |
| IT2 | A off the domain: native 24,021 FIX (24,021 ASan reports for p1, one per FIX case), 0 DIFF, 0 BOTH, 0 BREAK; 7,640 of them have a hitsBug argument. T: 13,920 FIX, which is the 24,021 less A's 10,101 cases at D = 0, not run; 5,730 of them have a hitsBug argument. | **HOLDS** |
| IT3 | B: DIFF 1,801, every one with a hitsBug argument; FIX 2,019; on both axes. | **HOLDS** |
| IT4 | p2: 0 ASan reports in 60,605 native runs. On T, every p2 run agrees with the model, whose p2 never faults (0 of 60,605), so T's p2 never stuck. BREAK = 0 on every axis. | **HOLDS** |
| IT5 | Disagreements with the model, case by case: native 0 of 40,403 (A) and 0 of 20,202 (B), exact on result, cells and fault site; T 0 of 30,302 (A) and 0 of 20,202 (B). | **HOLDS** |
| IT6 | `--mutant-fix`: domain cases not EQ = 8,191 in A and 8,191 in B on the model, the native axis and T's axis, with 0 disagreements with the mutant's model on either axis. **RED FIRES on all four (axis, population) pairs.** `--mutant-domain` (model only, at the pin): 3,820 in A and 3,820 in B, FIRES. | **HOLDS** |
| IT7 | 0 Lean builds. `git diff --name-status b77dcc3 80a9299` lists only the PREDICTIONS file and the tool. Scratch is under ~/bench-dry/vir-row704/. One process at a time. **The RSS cap was never hit** (the tool exits 9 over it, and both runs exited 0). **The peak itself was NOT printed:** this tool, unlike row 552's, has no line for it. | **HOLDS** (the peak unmeasured, named) |

**Step 1 whole: 7 of 7 HOLD.** No prediction moved. The instrument was amended twice, before any reading.

## Conduct (disclosed)
- **Two chains were stopped by their author and their outputs never read.** In the first, ASan spawned `atos` per fault. In the
  second, each ASan abort went through macOS's crash reporter: `p1-*.ips` files for today's runs were written into the user's
  DiagnosticReports, and they are still there. Each stop is recorded in the pin's amendments and in the exec registry
  (row704-census, row704-census2: retired with the reason).
- Two instrument probes ran before their runs, each on hand cases outside the population: T's NULL encoding (one case), and the
  native rate (200 copies of V1). Neither is a measurement of the population.

## What this does NOT claim
- That the population is exhaustive. It is row 552's (arguments up to length 3, 2 or 1 for k = 1, 2, 3, over a 9-byte alphabet)
  plus B's tail variant. Step 2 is the theorem over every input.
- Anything about optimized builds, sudo's real caller (G1, SURVEY-SUDO) or the x86 we proved (row 705).

**What would show this file wrong:** a figure that `python3 -I tools/sudo_item5.py <new dir>` (and with `--mutant-fix`) at 80a9299
does not reproduce.
