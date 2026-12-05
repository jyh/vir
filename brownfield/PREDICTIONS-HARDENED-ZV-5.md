# PREDICTIONS — STATUS-vir row 734 stage 4c: the hardened size function on its MAIN side at "a"

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE the object exists.

## The object
`Brownfield/S2B/X86MainZj.lean`: the word run of the hardened table from G's start state at "a" (`s0Zj`); `okZj : okRun layZ … 1000
s0Zj = true` by `decide +kernel` (fuel 1000 is a BOUND: `okRun` holds at any fuel at least the stop index + 1); `#eval` of the
stop index, for the record; `cares_size_x86j_mainZ := left_of_noRes cares_size_x86j_closedZ (okRun_sound okZj)`, its type
INFERRED. WRunOk (row 729) is reused unchanged.

## Predictions
| id | prediction |
|---|---|
| HM1 | GREEN at the first build; `#check @cares_size_x86j_mainZ` prints `∃ mm ws m', S3.R3 … (.done ws, m') … ∧ VIRC.B.VRel …` with no `∨` and no `ResWhy`; the three axioms; 0 `sorry`. |
| HM2 | The printed stop index is greater than the plain run's 33 (the poison statement adds word steps per loaded byte) and at most 1000. |
| HM3 | **The red** (attempts/X86MainZjMutF.lean, audit): fuel 10 (below any stop index this run can have): **ONE error at `okZj`'s `decide`**; the site in the addendum. |
| HM4 | Budget ≤ 3 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## ADDENDUM 1 — the red's site (2026-12-05 11:26 PST, before the red is built; X86MainZj's first build bf-488 is queued)
- attempts/X86MainZjMutF.lean: `okZj` at fuel 10 (`diff`: that line only). **HM3's site: :17:71**, the `decide +kernel`
  of `okZj` (line and column read from the file by this command). No prediction moves.
