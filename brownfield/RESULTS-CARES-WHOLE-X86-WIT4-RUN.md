# RESULTS-CARES-WHOLE-X86-WIT4-RUN — STATUS-vir row 807 (c): the whole of c-ares's two x86 statements CLOSED at one instance

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-CARES-WHOLE-X86-WIT4-RUN at
166e53ab (before bf-865). **5 of 5 HOLD. P1's guard clause held only VACUOUSLY: the guard saw nothing (a FINDING, fixed below).**

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS (guard clause vacuous) | bf-865 (target `Brownfield.S2B.X86WitW4Run`, ticket P1): `saltbuild EXIT=0`. Errors 0 in each order, 0 `declaration uses 'sorry'`, 0 lines naming a timeout or maxHeartbeats. `Built Brownfield.S2B.X86WitW4Run`, 68.8 s from the log's start to its end. **The guard did not stop it, but it never SAW it:** logs/footprint-bf-865.out reads `MAX footprint_kb=0`. By hand, `footprint -p` read **21 GB** at 11:30:48 and 11:30:53 PST, under the 32 GB limit |
| P2 | HOLDS | The target's own 4 lines: `of_endB` `[propext, Quot.sound]`; `end4`, `cares_whole_x86j_value_closed4` and `cares_whole_x86j_out_closed4` each `[propext, Classical.choice, Quot.sound]` |
| P3 | HOLDS | bf-866 (the red): `saltbuild EXIT=1`, exactly ONE error in each order, at 34:11, `unsolved goals` (case `ret.none`, `h : none.isSome = true`) |
| P4 | HOLDS | `git diff --diff-filter=MDR --name-only 166e53ab^ 166e53ab` printed nothing |
| P5 | HOLDS | 4 logs: bf-863 and bf-864 probes, bf-865 and bf-866 of record. The price said 2 to 6 |

## What stands
- **The whole of c-ares `ares_create_query` 1.12.0, compiled to x86-64, has its two x86 statements CLOSED at one instance**
  (dnsclass 1, type 1, id 4660, rd 1, max_udp_size 0, name "a"). `cares_whole_x86j_value_closed4` and
  `cares_whole_x86j_out_closed4` carry no hypothesis. Each says that the x86 machine started at the program's base, with this
  store, this layout and this CPU, reaches at some step count either a state R3-related to the word run's `done` (with the
  value, and in `_out` the heap's query bytes and the two out-words) or a resource exit.
- **The source run in the kernel:** ONE Boolean check, `endB (run₂ 2000 cfg4) = true`, by `decide +kernel` (1,789 steps,
  bf-863's count), about 69 s at about 21–22 GB of footprint. A GENERIC lemma (`of_endB`) turns it into the run's end and the
  atom's value. No elaborator `rfl` was used; that hung for 14 min on this term (bf-790).
- The price page priced (b) + (c) + (a) at 6–14 logs. (b) and (c) took 11: (b) 7, (c) 4. (a) is not needed.

## FINDING: the footprint guard was blind to module builds (fixed, controlled)
- tools/footprint_guard.sh matched the lean process by `comm`. In `ps -axo pid=,comm=,command=`, macOS truncates `comm`
  to 16 characters (the first 16 of the toolchain's absolute path) when lake runs lean by its full path, so `lean$` never
  matched. bf-865 read 0.
  The audit probes (bf-854, 855, 858, 863, 864) were seen, because their `comm` reads short.
- This is the guard's SECOND false zero on a module build. The first was bf-852, the `lean -M` form; its fix was "not yet
  exercised", and bf-865 is that fix's first module build.
- **Fix:** match the command line's FIRST WORD (the executable path). **Control** (logs/footprint-guard-ctl-807.out): a fake
  `lean` (a symlink to /bin/sh) at a 105-character scratch path. The old match printed nothing and the new one printed its
  pid. End to end, the fixed guard sampled it three times (MAX 2,192 KB) and exited when it ended.
- NOT yet exercised on a real module build. The next module build under the guard is that exercise.

## What this does NOT give
- **One instance, not the theorem.** The general statements stay parametric, with their premises.
- **The resource-exit branch stays.** The walk (a) would remove it (adler's `left_of_noRes`). It is optional.
- **No headline reads GROUNDED yet.** `cares_whole_x86j_value` and `_out` are on no headline list, and harness/headline_apps.py
  grounds a list theorem only through a library `example` that applies it (or a closed, logged probe declaration). These
  files apply it inside `def`s. STATUS row 809.
