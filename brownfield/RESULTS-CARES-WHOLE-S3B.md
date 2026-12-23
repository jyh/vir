# RESULTS-CARES-WHOLE-S3B — STATUS-vir row 792 S3b: the whole's LLVM selects, stepped, scored

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3B, pinned at
33627f9 before any build. Two logs: bf-711 (EXIT=0) and bf-712 (EXIT=1, the control as predicted).

## Verdict: 5 of 5 HOLD, at the first build
`letSelT_rule` and `letSelF_rule` (Brownfield/S2B/StepS.lean, `vrunVWS`) step an LLVM select the context decides. With them,
blocks 4 and 52 of the whole, which hold its four selects, step under max_udp_size = 0 and ≠ 0. The S3a stepper `vrunVWF` stops at
each block's first select.

| id | verdict | the measurement |
|---|---|---|
| WS3B-1 | **HOLDS** | At the pin the generator regenerated both files, `cmp` 0; its default and `--s3a` outputs were unchanged, `cmp` 0 each. No fix followed. |
| WS3B-2 | **HOLDS** | bf-711: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `letSelT_rule`, `letSelF_rule`, `w4`, `w4n`, `w52` and `w52n` print [propext, Classical.choice, Quot.sound]. |
| WS3B-3 | **HOLDS** | bf-712: `saltbuild EXIT=1`, exactly 2 errors in both orders: `w4_F` at its `exact jWj (H6 _)` line (:21:19) and `w52_F` at its `refine ite_cases` line (:30:23). `w4_green` and `w52_green` carry 0. |
| WS3B-4 | **HOLDS** | 2 logs. S3 now stands at 4 (bf-709 to bf-712), the bottom of its priced 4–12. |
| WS3B-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 33627f9^..33627f9` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## S3 after S3a and S3b
Every shape in the 27 blocks no proof covers now has a stepper rule (logs/cares-whole-s3-census-2.out):
- regions 2–4: StepW;
- the gep-chain probe: StepG;
- the select: StepS;
- the poison join: StepJ;
- movechk guards and decided branches: StepperV.

What remains is proof work, not tooling:
- the three loops: strlen b1–b3, the header memset b6–b9, the OPT memset b47–b50;
- the straight-line blocks: b0, b5, b10–b12, b14–b18, b46, b51 (b13, b4, b52, b53, b54 and b55 exist as CPS lemmas). b46 and b51
  carry stage 3's heartbeat flags.
- Then S4: the claim against `query`.
