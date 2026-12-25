# RESULTS-MUSL-ITEM5-P5A — STATUS-vir row 860, P5a: v1.1.1's spec `walk1` and the domain of musl's packet part 5, scored

Scored 2026-12-07 by the 225th vir head on local branch `brownfield-layer`, against PREDICTIONS-MUSL-ITEM5-P5A pinned at
**ebd55e86** before any build. **7 of 7 HOLD.** **B1's ASSUMED contract binds every statement:** `end` and `src` are offsets
into base's region, 0 ≤ src ≤ end = the message's length.

Three logs, all P1, one chain on an idle queue (03:03:09–03:04:01 PST, from each log's own start and end stamps by `date`):

| log | target | `saltbuild EXIT` | sha256/16 | lines |
|---|---|---|---|---|
| bf-1008 | `Brownfield.DnSpec1` | 0 | 5ccf86ad65d8af2a | 6 |
| bf-1009 | audit `attempts/DnSpec1Red.lean` | 1 | e8233248ff6301ee | 18 |
| bf-1010 | audit `attempts/DnSpec1MutV1Room.lean` | 1 | 71e6bac5e44887db | 21 |

## What is now checked
`Brownfield/DnSpec1.lean` states v1.1.1's `__dn_expand` as a function at fuel (`walk1`, `dnSpec1`, `dnOut1`). Beside it are
the two clauses of packet part 5's domain at v1.1.2's bound (`dnEnds1`, `dnFits1`, `dnDom1`). On every one of the census's
611 cases, the kernel checks three things against the native binaries:
- **C1:** the domain holds exactly where the native class of the pair is AGREE (611 examples).
- **C2:** where native v1 returns, v1.1.1 at fuel `end` gives that return value and dest's cells (594 examples).
- **C3:** in the domain, v1.1.1 at the bound IS v1.1.2's `dnSpec`; off it, where v1 returns (T3, T4, T11), it is not (594
  examples).

Two controls go red where pinned:
- Four value reds show that each domain clause can fail ALONE (T11 by END, D1 by COPY).
- A definition mutant gives v1.1.1 v1.1.2's shrinking room test. C1 then reds at exactly the census's four OVERFLOW cases
  (and D1's head example), and nowhere else. So the C1 examples separate the two room tests, which are the one difference
  the domain is about.

LIMITS:
- The census's cases only (lengths 1..12 over a 10-byte palette, seed 834, plus the 11 targeted, three of them 255 to 257
  bytes), space ≥ 0.
- The domain is CHECKED on these cases, not proved. P5b proves `walk1` at the bound = `dnSpec` in the domain.
- The fuel-`end` reading (an ending v1.1.1 walk visits each offset once) is an argument, not a Lean theorem.
- C2 compares return values and dest cells, not reads.
- The generator runs both native binaries on every case. Under load an ASan report can pass the 5 s limit, and the generator
  then REFUSES (P051 at load 14, P5A-1). A refusal writes no file.

## Scores
| id | verdict | evidence |
|---|---|---|
| P5A-1 | HOLD | Before the pin, all three regenerations were `cmp` 0. At scoring, from the pinned generator (`git diff HEAD -- tools/dn_spec.py` rc 0), `--lean` and `--lean1` again gave `cmp` 0 against DnSpec.lean and DnSpec1.lean. The mutant's scoring regeneration first **REFUSED**: native v1 on P051, an OVERFLOW case, read `OTHER` (a timeout while ASan was writing its report; load average 13.99 at 03:06 PST). This is the generator's own guard (row 840's rule), not a disagreement. Re-run once at load 13.27: rc 0, `cmp` 0. |
| P5A-2 | HOLD | bf-1008: `saltbuild EXIT=0` (log line 5); `✔ [5/5] Built Brownfield.DnSpec1 (28s)`; 0 errors by the union of both orders and 0 lines with `error`; 0 `sorry`; 0 home paths. |
| P5A-3 | HOLD (vacuous) | P5A-2 held, so there was no failure to classify. No resource option was needed beyond the pin's 260 `maxRecDepth` lines. |
| P5A-4 | HOLD | bf-1009: `saltbuild EXIT=1`, no abort. Exactly 4 errors by the union of both orders and by plain `grep -c error` (4), at 13:121, 16:46, 19:49 and 22:88 (R1–R4). The needle `proved that the proposition` occurs 4 times; each message reads ``Tactic `decide` proved that the proposition … is false``. |
| P5A-5 | HOLD | bf-1010: `saltbuild EXIT=1`, no abort. Exactly 5 errors by the union and by plain `grep -c error` (5), at lines 90, 109, 448, 1563 and 2989 (columns 51, 68, 72, 70, 57). Each is the pinned `¬dnDom1` example (D1's head, T1, P051, P259, P522), and each carries the needle (5). No other example reds: the log has no other error line. |
| P5A-6 | HOLD | 3 logs (bf-1008..1010), one over the price's 1–2, as pinned. |
| P5A-7 | HOLD | `git diff --name-only --diff-filter=MDR ebd55e86^..HEAD` lists exactly `brownfield/tools/dn_spec.py`, measured at ebd55e86 before this file's commit. |

## Next
P5b, the spec relation: in the domain, `walk1` at `dnBound en` equals `dnSpec`. The proof is an induction on the fuel with the
two walks in step and the invariant |out| ≤ min(space, 254), plus fuel monotonicity for a walk that has ended. The C3
examples are its closed instances. Priced 80–150 lines, 1–3 builds; predictions pinned before its first build.
