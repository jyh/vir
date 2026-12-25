# PREDICTIONS-DN-M2-X86-S3P — STATUS-vir row 874, stage 3's PROBE for the agent-written musl fix M2 (pinned before bf-1030)

Written 2026-12-07 by the 234th vir head on local branch `brownfield-layer`, before any stage-3 Lean for M2's term. The probe
`attempts/DnM2X86S3Probe.lean` (hand-written, in this pin) is NOT a result: five examples enter one block each of GreenDnM2H's
`FatDnM2` under stage 3 (`SrcInRange`), print their goals (`trace_state`) and end in `sorry` at the jump leaves. It reads the
points PRICE-MUSL-M2-X86-S3 (7a08760a) left open for the outer loop's measure. **ASSUMED (B1, T's ONE-REGION rule): end and src
are offsets into base's region within its length.**

## What the probe carries (hand-written, three lemmas)
`goRD` (v1.1.2's entry rule at M2's dispatcher: `splitN 54`, `DNV.M2.dnM2_chain`, `hinr [DNV.One.sDn1]`); `sxB`/`sxBP` (copied
from v1.1.2's S2B/SrcDn.lean, the sext bound at the stepper's spelling); **`sleY`**, new: b11's compare at a FREE word j,
`(ofInt 64 e).sle (y.signExtend 64) = decide (e ≤ y.toInt)` for e in i64, where GreenDnJ3's `sle_sx` takes j as `ofInt 32 a`.

## Predictions
| id | prediction |
|---|---|
| XM1 | bf-1030 (`PRIO=P1 ./logged-build.sh bf-1030 attempts/DnM2X86S3Probe.lean`): `saltbuild EXIT=0`, **0 errors** in both orders (`:L:C: error` 0, `^error:` 0); exactly **5** "declaration uses 'sorry'" warnings, one per example (lines 50, 58, 74, 85, 95). |
| XM2 | **E0 (b0):** `vrunRSNJ` splits the clamp's test unaided: **2 goals**, each a JUMP into `FatDnM2`, at tags 1 and 2. |
| XM3 | **E11 (b11):** three letOps step by `iterate 3`; in each case `srcR_ite_true/false` with `sleY` closes the test (no error at lines 63–71); **1 goal per case**, a JUMP at tag 12 (p ≤ j) and at tag 13 (j < p). The spelling of `p − 0` in the stepped compare is READ, not predicted. |
| XM4 | **E13 (b13):** with `sxBP s_j` in context, the guard `0 + ix = 0` splits by `srcR_iteB (by hinr …)` and the else arm's base probe at ix − 1 steps: **2 goals**, each a JUMP at tag 26. The p slot's spelling at the jump is READ (the loop's measure must name it). |
| XM5 | **E18 (b18):** `srcR_mopW` takes `chk subNsw`: **1 goal**, a JUMP at tag 19 with the space slot a free word `y`. |
| XM6 | **E19 (b19):** `srcR_mopW` takes `chk addNsw j (−1)`, the test `dec ≠ 0` splits: **2 goals**, JUMPs at tags 20 and 21, j a free word `y`. |
| XM7 | `#print axioms`: `sxBP` and `sleY` each within `[propext, Classical.choice, Quot.sound]`. |
| XM8 | 1 log, bf-1030 (the re-price's S3p estimate: 1). |

## What would show the re-price's design wrong (read from this probe)
- XM3 failing: `sleY` not unifying with the stepped compare (its implicit widths, or `p − 0` vs `p` making `e` a term omega
  cannot bound) means b11 cannot hand the pointer path its fact, and the lexicographic measure loses its pointer half.
- XM4's p slot spelled so that no lemma relates it to `s_j.toInt` (then the measure's pointer step must be restated).

## Not in this probe
Heartbeats (b9, b20, b21 are v1.1.2's b11, b22, b23 code, with readings in RESULTS-DN-X86-S3B); the frame; the loops.
