# PREDICTIONS-FOOTPRINT-GUARD-949 — STATUS-vir row 949: footprint_guard's fence ON BY DEFAULT, pinned before the guard changes
Pinned with its instrument, tools/footprint_guard_test.sh (T5 and T7 are new; every case now runs its fakes with a set cwd and
has its own log with a timer). The guard is tools/footprint_guard.sh as of 8ab5982d until the next commit. No Lean. Fakes only:
symlinked sleeps named `lean` under a random-token directory, the needle is that token, and only the test's own pids are signalled.

## The design, changed from the row's wording, and why
The row asked for the project's toolchain lean (lean-toolchain → its elan path) as the default fence. Two facts at the object
say that fence would be blind or useless:
- **An audit build would not match it.** saltbuild's audit arm runs `lake env lean -M …`. The v4.32.0-rc1 toolchain's
  `src/lean/lake/Lake/CLI/Actions.lean:20-21` spawns that command BY NAME (`IO.Process.spawn {cmd, args, …}` with cmd `lean`), so
  the process's first word is a bare `lean`. A path-equality fence never sees it, and the guard would read MAX 0 forever. That is
  the failure bf-865 met with `comm`. A module build is spawned by absolute path (`Lake/Build/Actions.lean:60`, `cmd :=
  lean.toString`).
- **It would not separate projects.** salt builds on the same toolchain (v4.32.0-rc1).
**The fence built instead: the lean process's working directory.** Lake's compile spawn sets no cwd (`rawProc` with none), and
saltbuild does not `cd`. So every lean that a brownfield build starts, audit or module, runs in the directory the build was
started from. The default ROOT is the guard's own project root (the directory above tools/). A lean is watched only when its cwd
(from `lsof -d cwd`) is ROOT or below it. A needle-matching lean outside ROOT is printed once as SKIPPED.
`FOOTPRINT_GUARD_ROOT=<dir>` moves the fence. `FOOTPRINT_GUARD_ROOT=any` is the explicit opt-out (the old reach). A ROOT that is
not a directory is REFUSED with rc 4. `FOOTPRINT_GUARD_EXE` (row 945) still narrows further when set.

## Predictions
| id | prediction |
|---|---|
| FB1 | RED FIRST: the test at this pin against the guard as pinned (8ab5982d's) reads T1, T2, T3 and T3b PASS, **T5 FAIL with STOPPED=O** (O gone, P alive, SKIPPED(O)=0), **T7 FAIL** (no REFUSED line, rc 0 when the timer ends it), and `4 of 6 pass`, rc 1. |
| FB2 | As pinned, reported: T4 STOPPED=B. T6 STOPPED=O (the old guard ignores FOOTPRINT_GUARD_ROOT). |
| FB3 | The new guard reads `6 of 6 pass`, rc 0. T5: STOPPED=P, O alive, P gone, rc 0, SKIPPED(O)=1. T7: one REFUSED line, rc 4. |
| FB4 | The new guard, reported: T4 STOPPED=B, unchanged. The row said T4 would move; under the cwd fence it does not, because T4's fakes run in ROOT. T6 STOPPED=O with SKIPPED(O)=0: the opt-out restores the old reach. |
| FB5 | Backward mutant `nocwd` (the cwd test removed, one sed line): T5 FAIL with STOPPED=O. Every other case is as FB3, and the run reads `5 of 6 pass`, rc 1. |
| FB6 | Mutant `rootoff` (the default ROOT derived as tools/ instead of its parent, one sed line): T1, T2, T3, T3b and T5 FAIL, with no STOPPED line in any of them, because no fake runs under tools/. T7 PASSES, since it sets the root. The run reads `1 of 6 pass`, rc 1. |
| FB7 | Every STOPPED pid in every run is one of the test's own fakes, never OTHER. No fake directory is left behind. |
