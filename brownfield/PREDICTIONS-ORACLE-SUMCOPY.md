# PREDICTIONS — STATUS-vir row 780 (second program): sum_copy's native census and its x86-64 TEST ORACLE

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/sumcopy_oracle_x86.py has built or run
anything. No Lean. PRICE-ORACLE-X86's arm O1 for `sumcopy_x86j` (S2B/X86Sfj.lean:45; its conclusion is
`valOf (b32 (sumTo f p (min n 16)))`). sum_copy (the 12-04 spike's program) had no native census; this tool adds a harness
(controls/sumcopy-native/main_sumcopy.c, committed with this pin) and runs it on arm64 and on x86-64 in one pass.

## Measured before the pin (not predictions; Python only, a scratch script loading the pinned tool)
- **The TIE:** the tool's spec is the text it checks: X86Sfj.lean names `valOf (b32 (sumTo f p (min n 16)))` exactly once, and
  Green.lean holds `sumN`'s definition and `sumTo`'s exactly once each (the sum of the first max(0, min(n, 16)) cells).
- **The census:** 260 cases (26 values of n from -2^31 to 2^31 - 1 × five patterns × two block lengths, exactly
  max(0, min(n, 16)) and 16); 0 outside `sumcopy_x86j`'s domain; proved values from 0 to 4,080.
- The spec mutant (clamp 15) separates **56** cases from the proved value.

## The object
tools/sumcopy_oracle_x86.py and controls/sumcopy-native/main_sumcopy.c (both committed with this pin): three builds with ASan of
the harness + object/sum_copy.c: N arm64 -O0 -g (the native control), A `-arch x86_64` -O0 -g, B `-arch x86_64` -O2 -g. ONE run,
its output in logs/oracle-sumcopy-x86.out.

## Predictions
| id | prediction |
|---|---|
| OM0 | The tool's TIE line reads 1, 1 and 1. |
| OM1 | All three builds rc 0; `file`: arm64 for N, x86_64 for A and B. |
| OM2 | At N, A and B: **260 of 260** cases equal to the proved value; ASan reports 0 (the harness gives a 0-length source no block at all, and no correct run reads it); rc 0. |
| OM3 | The spec mutant differs from each build's run on **56 of 260** (it follows from OM2). |
| OM4 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` lists 0; with `A`, the control). |

## What would show this file wrong
any OM line other than predicted; this file edited after the run, except a dated addendum.
