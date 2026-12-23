# PREDICTIONS-FOOTPRINT-GUARD-945 — STATUS-vir row 945: footprint_guard's STOP path and its parse
Pinned BEFORE tools/footprint_guard.sh changes, together with its instrument, tools/footprint_guard_test.sh. No Lean. The
finding is evidence's O111 rank 5 NOTE 6: the STOP path had never been exercised, and an unparsable `footprint` line read as
kb = 0 and never stopped.

## The hazard, and the fence
The guard picks its process with `ps -axo pid=,command= | grep -F NEEDLE | awk '$2 ~ /(^|\/)lean$/'` and `head -1`. So any
process whose executable is named lean and whose command line holds NEEDLE can be signalled, another seat's build included,
whenever the needle is not unique. Two measures make the test safe:
- **By construction:** every fake is a symlink to /bin/sleep named `lean`, under a scratch directory whose name carries a random
  token. The needle is that token, and the test signals only pids it spawned (`$!`). This holds for both the old guard and the
  new one, so the red runs below are safe.
- **In the tool:** a new, opt-in `FOOTPRINT_GUARD_EXE`. When it is set, the match is `$2 == FOOTPRINT_GUARD_EXE` exactly, so a
  run can restrict the guard to one executable path. When it is unset, the match is unchanged.

## The change, declared
- The fence: `FOOTPRINT_GUARD_EXE`, as above.
- **The parse fails closed.** A `footprint` line that is not `Footprint: <number> <KB|MB|GB>` is no longer read as 0. If the pid
  is gone, the sample is skipped (the process ended between `ps` and `footprint`). Otherwise the guard prints
  `UNREADABLE pid=… line=[…]`. After 3 such samples in a row it prints `REFUSED: …`, then the MAX line, and exits with rc 3, so a
  blind guard says it is blind.
- Every other line and exit is unchanged.

## Predictions (the test's cases; footprint_guard_test.sh prints one line each)
| id | run | prediction |
|---|---|---|
| FG1 | RED, the guard as pinned, T1 (fence) | `T1 fence    FAIL  STOPPED=B A=alive B=gone`: the old guard ignores the fence and takes B, the first lean with the needle |
| FG2 | RED, as pinned, T3 (a `12 TB` line) | `FAIL`: 0 UNREADABLE lines, 0 REFUSED lines, `MAX footprint_kb=0`, guard rc 0, and the fake gone (the guard samples until it exits, about 40 s) |
| FG3 | RED, as pinned, T3b (an empty line) | as FG2 |
| FG4 | RED, as pinned, T2 (control) and T4 (default) | T2 `PASS` (no STOPPED line, MAX > 0, rc 0). T4 `STOPPED=B` |
| FG5 | the new guard, T1 | `PASS`: STOPPED=A, A gone, B alive, guard rc 0 |
| FG6 | the new guard, T2 | `PASS`, as FG4's T2 |
| FG7 | the new guard, T3 and T3b | each `PASS`: 3 UNREADABLE lines, 1 REFUSED line, `MAX footprint_kb=0`, the fake alive at the guard's exit, guard rc 3 |
| FG8 | the new guard, T4 (no fence) | `STOPPED=B`, as FG4: the default match is unchanged |
| FG9 | totals | as pinned: `footprint_guard_test: 1 of 4 pass`, rc 1. The new guard: `4 of 4 pass`, rc 0 |
| FG10 | safety, every run | every STOPPED pid is one the test spawned in that case (never `OTHER`); no process outside the test is signalled |

## What would show this page wrong
- The pid order: if A gets a lower pid than B, the old guard takes A and FG1 reads PASS. ps lists by pid, and B is spawned
  first.
- `footprint` printing a line for a symlinked `sleep` in a different form (probed once before this pin: `Footprint: 1120 KB`).
- The parse regex rejecting a real `footprint` line that the old `case` accepted. T2 is the control on a real reading.

## LIMITS
The fence binds only when a caller sets it: a real build run without it keeps the old match, and a non-unique needle can still
reach another lean. The test exercises TERM on a sleep, not on lean (a real lean's response to TERM is not read). The race skip
(pid gone between `ps` and `footprint`) has no test that forces its timing.
