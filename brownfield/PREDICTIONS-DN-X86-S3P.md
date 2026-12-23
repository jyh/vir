# PREDICTIONS-DN-X86-S3P — STATUS-vir row 850, stage 3's PROBE for musl v1.1.2 `__dn_expand` (pinned before bf-966)

Written 2026-12-06 by the 215th vir head on local branch `brownfield-layer`, before any stage-3 Lean for this term. The probe
`attempts/DnX86S3Probe.lean` (hand-written, in this pin) is NOT a result: ten examples enter one block each of GreenDnJ's
`FatDn` under stage 3 (`SrcInRange`), print their goals and end in `sorry` at the jump leaves. It reads what the frame and the
generator (S3b, next) must be built around. **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region
within its length.**

## Measured before the pin (no Lean)
- `python3 -I tools/weighted_planner.py --price dn_v2_j`: CP1 IDENTICAL (95,549 B, sha256/12 277f67f70f2e); WALKED 1,792,140,
  FLAGGED b11 216,284 · b22 233,503 · b23 240,132; PINNED 1,482,941 (b23 alone). Equal to PRICE-MUSL-DN-0B §1.
- `python3 -I tools/block_tree.py dn_v2_j 0 … 31`: 32 blocks read whole. The slots (sDn): x.1 space, x.2 retval, x.3 space.addr,
  x.4 len, x.5 i, x.6 j, x.14 cond (bits 32); x.7 end.addr, x.8 src.addr, x.9 p, x.10 dend, x.11 dest.addr, x.15 end, x.16 src
  (Int); x.12 base, x.13 dest (caps). Int arithmetic sits in b3 (`dest.addr + ix`, ix = toIntS (sext cond)), b7/b13
  (`end − 0`), b9 (`p + 1`), b11 (`p + 0`, `p + 1`), b12 (`p + 2 − src`), b15 (`0 + ix`, ix from j), b17 (`end − p`), b18
  (`dend − dest.addr`), b22/b23 (`p + 1`, `dest.addr + 1`, and their `− 1` probes), b25 (`p + 1 − src`).
- **Three prim guards no stage-3 rule decides:** b3 `dest.addr + ix = 0` (cond may be 0) and then `p = end` (B2), b9
  `p + 1 = end`, b15 `0 + ix = 0` (j may be 0). vstepRSN DECIDES a `.prim` guard or fails; it splits only a prim-free or
  `not[const]` test. b22's and b23's guards (`p + 1 = 0`, `dest.addr + 1 = 0`) are decidable from 0 ≤ p, 0 ≤ dest.addr.
- **The outer loop's measure needs b7's test as a FACT:** i is the only monotone slot (p jumps back at b15: musl's pointer
  loop guard), and stage 3's steppers only SPLIT b7's constant test. L2 decided it by cases (GreenDnJ3's d7, `sx_slt`); the
  stage-3 rules `srcR_ite_true/false` (S2B/SrcR.lean:33–41) take the same proof. The inner copy loop's measure is
  (Ld − dest.addr), from dest's movechk probe in b22 (srcR_stR keeps no index fact; the probe's srcR_ldR does).
- Three checked ops: b11 `chk shl … 8` (faults only at a shift ≥ 32), b17 `chk addNsw (zext b) 1` and b21 `chk addNsw j (−1)`
  (j needs no value at stage 3: srcR_mopW, every word), b29 `chk addNsw i 2` (the measure's slot: srcR_mop with L2's addNsw2).

## Predictions
| id | prediction |
|---|---|
| XP1 | **E3a (b3):** `vrunRSNJ` stops at b3's first `ite` (the guard on `dest.addr + ix`): 1 goal, an `.ite`. Its spelling of the phi slot (sext, toIntS) is READ, not predicted. |
| XP2 | **E3b (b3):** with cond's i32 bounds (sxB, sxBW), `srcR_iteB (by hinr [Atom.InR₂])` closes the guard's range; the else arm's dest probe at `dest.addr + ix − 1` steps by srcR_ldR; the second guard `p = end` is split; **4 goals remain, each a JUMP** (`.app FatDn …`). No error. |
| XP3 | **E7 (b7):** three letOps step by `iterate 3`; in each case the test is decided through `congrArg some (sx_slt … ).trans …`; one JUMP goal per case. No error. |
| XP4 | **E29 (b29):** `addNsw2` discharges the checked add; the stepper runs to **1 JUMP**. No error. |
| XP5 | **E17 (b17):** `vrunRSNJ` stops at the `chk addNsw` (B4's re-read of base's cell p and its poison join step unaided); `srcR_mopW` applies; the run ends in **2 JUMPs**. No error. |
| XP6 | **E9 (b9):** the stepper stops at its first term; the split leaves **2 JUMPs**. No error. |
| XP7 | **E15 (b15):** the stepper stops at the guard after two letOps; the split's `hinr` closes; the else arm's base probe at `ix − 1` steps; **2 JUMPs**. No error. |
| XP8 | **E11 (b11):** runs unaided to **2 JUMPs**: two loads, two poison joins, `chk shl` stepped by srcR_mop's `rfl`. |
| XP9 | **E22 (b22):** runs unaided to **1 JUMP**: both movechk guards decided false. |
| XP10 | **E23 (b23):** runs unaided (`vrunRSNJS`, the two selects by srcR_sel) to **1 JUMP**. |
| XP11 | **Heartbeats (elaboration and kernel, async off; jump leaves `sorry`):** E11, E22 and E23 each read between 0.5× and 2× its WALKED figure, and at least one reads over 200,000. |
| XP12 | **The build (bf-966):** `saltbuild EXIT=0`, 0 errors in both orders; one `sorry` warning per example (10); sxB and goRD's axiom lines within propext, Classical.choice, Quot.sound. |
| XP13 | **1 log** (bf-966). A red is a finding about the design, recorded against its row, and the probe is not edited to pass. |

## What would show the design wrong
- XP2 or XP7 red: the phi slot's (or j's) range does not reach `hinr` through `sext`/`toIntS` (then the frame carries cond and j
  as `ofInt 32` of a bounded Int, L2's form).
- XP3 red: b7 cannot be decided by cases at stage 3 (then a split-with-fact rule, generic, red first).
- XP5 or XP10 red: B4's re-read or a select needs a rule the steppers lack.
- XP11 above 2×: the frame cuts b22/b23 (a seat card) or takes a disclosed budget at a measured need.
