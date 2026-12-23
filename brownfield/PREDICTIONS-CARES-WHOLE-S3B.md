# PREDICTIONS-CARES-WHOLE-S3B — STATUS-vir row 792 S3b: the whole's LLVM selects, stepped when the context decides them (pinned before its build)

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why (measured, no Lean)
The S3 census's second run (logs/cares-whole-s3-census-2.out, 67a3bac) corrects a needle defect in its first. The first run
counted every `letE`-bound `ite` as a probe, so it found NO value select. There are 4: two in b4 (the heap size's
`max_udp_size ? 11 : 0`) and two in b52 (the 255-byte limit's). After S3a they are the one shape with no stepper rule. Each is
an `ite` on `max_udp_size ≠ 0`, the same case split the spec (`qbytes`, `query`) makes, so the context decides them.

## The objects
- **`Brownfield/S2B/StepS.lean`** (hand-written, generic) holds:
  - `letSelT_rule` and `letSelF_rule`: a select whose test the context decides, with the rest run on the chosen arm's value;
  - `vstepVWS h`/`vrunVWS h`: `vstepVWF h`, then these two, each test closed by the stepper's own `ite` simp set and `vomega`.
- **`tools/mk_cares_whole_s1.py --s3b`**, a new mode. The default and `--s3a` outputs are unchanged (`cmp` 0 each). It reads from
  T that b4 jumps to {5, 6} and b52 to {53, 54}, and which slots each jump changes: b4 → 6 `len`; b52 → 53 and → 54 `buflen`.
  Each continuation quantifies exactly those.
- **`Brownfield/GreenCaresWholeJS3b.lean`** holds `w4` and `w4n` (max_udp_size = 0 and ≠ 0; b4's NULL test is T's `true`, so
  only H6), and `w52` and `w52n` (the 255-byte value branch to 53 or 54 by `ite_cases`), all under `vrunVWS`, in CPS.
- **`Brownfield/GreenCaresWholeJS3bRed.lean`** holds `w4_F` and `w52_F` (= 0) under `vrunVWF`, the control with no select rule,
  beside `vrunVWS` twins.

## Predictions
| id | prediction |
|---|---|
| WS3B-1 | Both generated files equal a fresh regeneration (`cmp` 0), and the S1 and S3a pairs still do. |
| WS3B-2 | bf-711, `PRIO=P2 ./logged-build.sh bf-711 Brownfield.GreenCaresWholeJS3b`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All six theorems (`letSelT_rule`, `letSelF_rule`, `w4`, `w4n`, `w52`, `w52n`) print axioms within the standard three. |
| WS3B-3 | bf-712, `PRIO=P2 ./logged-build.sh bf-712 Brownfield.GreenCaresWholeJS3bRed`, ends with `saltbuild EXIT≠0` and exactly 2 errors: ONE in `w4_F` at its `exact jWj (H6 _)` line, and ONE in `w52_F` at its `refine ite_cases` line. The stepper stops at the first select in each. The two `_green` twins carry 0. |
| WS3B-4 | 2 logs. S3 then stands at 4 logs, the bottom of its priced 4–12. |
| WS3B-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |
