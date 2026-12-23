# RESULTS-FOOTPRINT-GUARD-949 — STATUS-vir row 949: footprint_guard's fence on by default, by working directory
Scored against PREDICTIONS-FOOTPRINT-GUARD-949 (pin **1b41c49b**, which carries the instrument tools/footprint_guard_test.sh). No
Lean. Reproduce from brownfield/:
- `bash tools/footprint_guard_test.sh` (about 3 min) prints object-NEXT887/row949/test-949.out.
- `bash tools/footprint_guard_test.sh <the guard at 8ab5982d>` prints red/test-as-pinned.out.
- `python3 object-NEXT887/row949/mutants_949.py` prints mutants-949.out.

Fakes only: symlinked sleeps named `lean` under a random-token directory, each run with a set cwd. The needle is the token, and
only the test's own pids are signalled.

## Verdicts: 7 of 7 HOLD
| id | verdict | measured |
|---|---|---|
| FB1 | HOLDS | as pinned: T1, T2, T3 and T3b PASS. T5 `FAIL  STOPPED=O O=gone P=alive … SKIPPED(O)=0`. T7 `FAIL  REFUSED lines=0 guard rc=0`. `4 of 6 pass`, rc 1 |
| FB2 | HOLDS | as pinned: T4 `STOPPED=B`. T6 `STOPPED=O` |
| FB3 | HOLDS | new: `6 of 6 pass`, rc 0. T5 `PASS  STOPPED=P O=alive P=gone guard rc=0 SKIPPED(O)=1`. T7 `PASS  REFUSED lines=1 guard rc=4` |
| FB4 | HOLDS | new: T4 `STOPPED=B`, unchanged. T6 `STOPPED=O … SKIPPED(O)=0` |
| FB5 | HOLDS | `nocwd`: T5 `FAIL  STOPPED=O`, every other case as FB3, `5 of 6 pass`, rc 1 |
| FB6 | HOLDS | `rootoff`: T1, T2, T3, T3b and T5 FAIL, no STOPPED line in any (T5 also prints SKIPPED for O, and P is skipped too). T7 PASS. `1 of 6 pass`, rc 1 |
| FB7 | HOLDS | every STOPPED pid in the four runs was the test's own A, B, O or P, never OTHER. Each run deletes its scratch directory |

## What changed (tools/footprint_guard.sh)
- **The fence is on by default.** A needle-matching lean is watched only when its cwd (`lsof -a -p PID -d cwd`) is ROOT or below
  it. ROOT defaults to the guard's own project root, the directory above tools/. The guard walks every candidate and takes the
  first inside ROOT. A candidate outside ROOT prints one `SKIPPED pid=… cwd=[…] (outside ROOT)` line.
- `FOOTPRINT_GUARD_ROOT=<dir>` moves the fence. `FOOTPRINT_GUARD_ROOT=any` is the opt-out, and T6 shows it gives the old reach. A
  ROOT that is not a directory prints REFUSED and exits rc 4 (T7), so a misspelt root cannot leave the guard watching nothing.
- `FOOTPRINT_GUARD_EXE` (row 945) still narrows further when it is set (T1).

## Why not the row's toolchain-path fence (found at the object, before the pin)
The audit arm (`lake env lean`) spawns lean by its bare name: the v4.32.0-rc1 toolchain's `Lake/CLI/Actions.lean:20-21`. So an
audit's first word is `lean`, and a path-equality fence would never see an audit build. A module build is spawned by absolute path
(`Lake/Build/Actions.lean:60`). Lake's spawn sets no cwd, and saltbuild does not `cd`, so both kinds run in the directory the
build started from. salt shares the toolchain, so a path would not separate the two projects in any case.

## LIMITS
- The fence assumes the build is started from the project's root or below it (logged-build.sh is run from brownfield/). A build
  started elsewhere is SKIPPED, and the guard says so. Pass `FOOTPRINT_GUARD_ROOT` for such a build.
- The cwd reading needs `lsof`. A pid whose cwd `lsof` cannot read is SKIPPED with an empty cwd. No case forces that.
- The fakes are sleeps. No real lean was run under the new guard in this row. Its cwd under lake was read from Lake's source,
  not measured on a live build.
