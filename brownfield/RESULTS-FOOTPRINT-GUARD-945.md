# RESULTS-FOOTPRINT-GUARD-945 — STATUS-vir row 945: footprint_guard's STOP path, fenced, and a parse that fails closed
Scored against PREDICTIONS-FOOTPRINT-GUARD-945 (pin **e048360c**, which carries the instrument tools/footprint_guard_test.sh). No
Lean. Reproduce from brownfield/: `bash tools/footprint_guard_test.sh` (about 1 min) prints object-NEXT887/row945/test-945.out.
`bash tools/footprint_guard_test.sh <the guard at e048360c>` prints red/test-as-pinned.out. Every fake is a symlinked `sleep`
named `lean` under a random-token directory, the needle is that token, and only pids the test spawned are signalled.

## Verdicts: 10 of 10 HOLD
| id | verdict | measured |
|---|---|---|
| FG1 | HOLDS | as pinned, T1: `FAIL  STOPPED=B A=alive B=gone`. The old guard ignored the fence and took B, the first lean with the needle |
| FG2 | HOLDS | as pinned, T3 (`12 TB`): `FAIL`, 0 UNREADABLE, 0 REFUSED, `MAX footprint_kb=0`, the fake gone, rc 0 |
| FG3 | HOLDS | as pinned, T3b (empty): the same |
| FG4 | HOLDS | as pinned, T2 `PASS` (MAX 1104 KB, no STOPPED line, rc 0), and T4 `STOPPED=B` |
| FG5 | HOLDS | new, T1: `PASS  STOPPED=A A=gone B=alive`, rc 0 |
| FG6 | HOLDS | new, T2: `PASS`, MAX 1120 KB, no STOPPED line, rc 0 |
| FG7 | HOLDS | new, T3 and T3b: each `PASS`, 3 UNREADABLE, 1 REFUSED, MAX 0, the fake alive at the guard's exit, rc 3 |
| FG8 | HOLDS | new, T4 (no fence): `STOPPED=B`, the default match unchanged |
| FG9 | HOLDS | `1 of 4 pass` rc 1 as pinned; `4 of 4 pass` rc 0 new |
| FG10 | HOLDS | every STOPPED pid was the test's own A or B, never OTHER, in both runs. No fake directory was left behind |

## What changed (tools/footprint_guard.sh)
- `FOOTPRINT_GUARD_EXE` is opt-in. When it is set, the process watched and signalled is the one whose executable equals it
  exactly. When it is unset, the match is the old one, and T4 shows it.
- A `footprint` line that is not `Footprint: <number> <KB|MB|GB>` prints UNREADABLE. A pid that is already gone is skipped. Three
  in a row print REFUSED and exit rc 3, so the guard says when it is blind. Before this change, both a `12 TB` line and an empty one
  read as 0, and no limit could stop the build.
- The header names both, and the test beside the tool.

## Found while doing it (a record)
The fleet's kill guard refused my first probe, which killed a pid found by a name search. That is the shape footprint_guard
itself uses on a real build. The test kills only by `$!`. The guard still finds its pid by search, and the fence narrows that
search to one executable path when a caller sets it.

## LIMITS
- The fence binds only when a caller sets it. A real build run without it keeps the old match, so a needle that is not unique
  can reach another lean. Making the fence the default would need every caller to pass the toolchain's lean path. That is a
  later row, not this one.
- TERM was exercised on a sleep, not on lean. The race skip has no test that forces its timing.
