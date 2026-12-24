# RESULTS: the name writer of c-ares 1.11.0 (CVE-2016-5180) as bytes, run, plain and with bounds checks (row 1083)

Scored 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-S4-CARES (84314e8d), which was pinned before either program was printed. Run of record `logs/s4cw-001.log`. Read on the same day by the 330th head, who wrote none of it (row 1088): the statements hold and no score changes. What that read put in is marked *row 1088*. `cares_test.py` was run again then, and printed the lines of `s4cw-001.log` and `s4cw-003.log`.

**In one line:** on 5,471 names, each in every room from 0 to one cell more than it needs, 35,291 cases: the unchecked code writes the C function's bytes every time, behind the buffer where they do not fit; the checked code does the same where they fit, and where they do not it ends in FAULT with the buffer full and no cell behind it changed.

These are tests. The theorems beside them are `wv_safe_iff`, `wvc_done` and `wvc_fault` (`../RESULTS-CARES-FAULT.md`), and `cares_p1_x86_value_tight_reaches` for the unchecked code.

## Scores
| id | verdict | measured |
|---|---|---|
| CB1 | **HOLDS** | plain 71,596 of 71,596 instructions, 327,426 bytes; chk 71,712 of 71,712, 327,948 bytes |
| CB2 | **HOLDS** | 5,471 of 5,471 names; the answer is -1 on 1,957 |
| CB3 | **HOLDS** | 35,291 of 35,291 |
| CB4 | **HOLDS** | 10,942 of 10,942 |
| CB5 | **HOLDS** | 24,349 of 24,349, of these 4,105 in a buffer of no cell, which is outside of `wv_safe_iff`, `wvc_done` and `wvc_fault` (a store there has no empty region); `wv_fault_small`, on the source, does not ask for a cell (*row 1088*) |
| CB6 | **HOLDS** | 24,349, all the cases where `out` does not fit |
| CB7 | **HOLDS** | 191 names; plain writes behind the buffer on 191, chk ends in FAULT on 191; on the other 5,280 both are right. `\.` in its room of 2: plain leaves 1, 46 and a 0 at place 2, chk leaves 1 and 46 |
| CB8 | **HOLDS** | at most 240 bytes of ENV, the arguments' 32 among them, and 40 of STACK, in both programs |

| control | what happened |
|---|---|
| CBX1 | plain judged by CB5: 0 of 24,349 pass |
| CBX2 | chk judged by CB5 with a room of one cell less: 0 pass |
| CBX3 | the constant 63 stands at one place in plain's code; made 64, it gives a wrong answer |

## What the test says that no theorem does
- **Where the fault is:** CB5 finds the buffer full with the first bytes of `out`, so what was refused came after the write to the last cell, and nothing behind it changed. `wvc_fault` says only that some access was refused.
- **That the name is untouched at a FAULT:** in none of the 24,349 cases did one of its cells change. `wvc_fault` is silent on it.
- **That these bytes are the program of the theorems:** XED decodes them to the instructions that Lean prints. The decoder and the comparison are tools.

## The runner, changed after the run of record
`run_cares.c` started a process for each case, as `run_sudo.c` does, and the 81,534 calls of the test took over five minutes. Now one process runs case after case, and a new one starts only behind a case that killed it. On two of the twelve shards of the cases, 11,764 rows, the two runners print the same bytes, and on two others, 11,764 rows more, they do so too (*row 1088*); a program whose first instruction is `ud2` gives DIED4 on each of five cases, and the runner goes on. The whole test again with the new one, `logs/s4cw-003.log`: the same lines, in ten seconds. (There is no log `s4cw-002` in this folder.)

## Limits
Rosetta 2, not an x86-64 processor. The names are all of up to 6 bytes over four byte values, and ten long ones at the limit of a label. A cell is eight bytes wide, so "behind the buffer" is not the byte behind a C array. It is one function of c-ares, cut out as `../object-CARES/` says.
