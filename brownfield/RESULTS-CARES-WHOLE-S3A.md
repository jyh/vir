# RESULTS-CARES-WHOLE-S3A — STATUS-vir row 792 S3a: the --gep-chain probe, stepped, scored

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3A, pinned at
1aaf51e before any build. Two logs: bf-709 (EXIT=0) and bf-710 (EXIT=1, the control as predicted).

## Verdict: 5 of 5 HOLD, at the first build
`letIteF_rule` (Brownfield/S2B/StepG.lean) steps T's `--gep-chain` probe: a FALSE test whose arm loads in bounds and returns 0.
The census had found this the one shape among the 27 uncovered blocks with no stepper rule. With it, `vrunVWF` steps block 13
of the whole: two probes, two heap stores, then a value branch. The two-rule stepper `vrunVW` stops at the first probe.

| id | verdict | the measurement |
|---|---|---|
| WS3A-1 | **HOLDS** | At the pin and at HEAD, `mk_cares_whole_s1.py --s3a` regenerates both files, `cmp` 0. The default mode regenerates the S1 pair, `cmp` 0. |
| WS3A-2 | **HOLDS** | bf-709: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `letIteF_rule` and `w13` print [propext, Classical.choice, Quot.sound]. |
| WS3A-3 | **HOLDS** | bf-710: `saltbuild EXIT=1`, exactly ONE error in both orders, in `w13_W` at its `refine ite_cases` line (:23:23). `w13_green` carries 0. |
| WS3A-4 | **HOLDS** | 2 logs, the first of S3's priced 4–12. |
| WS3A-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 1aaf51e^..1aaf51e` (the pin is the last object commit) lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## For the rest of S3
With StepW (regions 2–4) and StepG (the probe), every shape of the 27 uncovered blocks has a stepper rule
(logs/cares-whole-s3-census.out). What remains is proof work. Three loops need invariants: strlen b1–b3, the header memset
b6–b9 and the OPT memset b47–b50. The rest is straight-line, including b46 and b51, which carry stage 3's heartbeat flags (cut
when measured). Then S4.
