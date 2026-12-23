# RESULTS-DN-X86-S3P — STATUS-vir row 850, stage 3's PROBE for musl v1.1.2 `__dn_expand` (scored against pin 62c6c70a)

Scored 2026-12-06 by the 215th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-X86-S3P (pinned before
bf-966; no addendum). The probe is NOT a result: its examples end in `sorry`. **ASSUMED (B1, T's ONE-REGION rule): end and src
are offsets into base's region within its length.**

## Verdict: 9 of 13 HOLD; the stage-3 design stands with three corrections
bf-966 (`attempts/DnX86S3Probe.lean`): `saltbuild EXIT=1`, **6 errors** (`:L:C: error` 6, `^error:` 0): three from one cause in
the design (the sext width's spelling), three from my placement of `#count_heartbeats` after a docstring (a parse error each;
the counts still ran). 8 `sorry` warnings (the 10 examples less the 2 with errors);
sxB and goRD within propext, Classical.choice, Quot.sound; 0 home paths, 0 LEAN_PATH lines in the log.

| id | verdict | evidence (goal targets read by a script over the log's goals) |
|---|---|---|
| XP1 | **HOLDS** | E3a: 1 goal, `SrcInRange (Tm.ite …)`. The phi slot reads `(BitVec.signExtend WPair.p32_64.hi.n s_cond).toInt`. |
| XP2 | **FALSE** | E3b: 63:46 and 64:12 "unsolved goals" `inRange (da + (BitVec.signExtend WPair.p32_64.hi.n s_cond).toInt) = true` (and its `− 1`, the dest probe). The facts were at `signExtend 64` and `Width.w64.n`; the stepper writes the WPAIR spelling, a third atom to omega. The structure held: after both splits the goals were JUMP 5, 4, 5, 4. |
| XP3 | **HOLDS** | E7: JUMP→8 (iv < en), JUMP→30; `congrArg some (sx_slt …).trans …` decided each case. |
| XP4 | **HOLDS** | E29: JUMP→7 through `addNsw2`. |
| XP5 | **HOLDS** | E17: the stepper stopped at the `chk addNsw`; srcR_mopW; JUMP→19, JUMP→18. B4's re-read and its poison join stepped unaided. |
| XP6 | **HOLDS** | E9: JUMP→10, JUMP→11. |
| XP7 | **FALSE** | E15: 126:12 `inRange ((BitVec.signExtend WPair.p32_64.hi.n s_j).toInt − 1) = true` at base's probe (XP2's cause). The split itself closed (`0 + toInt`, hinr's `inR_zadd_toInt`); JUMP→28 ×2. |
| XP8 | **HOLDS** | E11: JUMP→12, JUMP→13 (`chk shl` stepped by srcR_mop's `rfl`). |
| XP9 | **HOLDS** | E22: JUMP→21. |
| XP10 | **FALSE** | E23 ran unaided but left **4** goals, JUMP→27 ×4: each select splits its continuation (srcR_sel's two arms), so b23's two selects quadruple the store and the jump. I read srcR_sel as one rest. |
| XP11 | **HOLDS (narrowly at both ends)** | E11 114,322 (0.53× of 216,284), E22 196,337 (0.84× of 233,503), E23 479,859 (**1.998×** of 240,132; over θ). |
| XP12 | **FALSE** | EXIT=1, 6 errors (above). |
| XP13 | **HOLDS** | 1 log, bf-966. |

## What S3b takes from this (the frame and the generator, next)
1. **The sext spelling.** A bound helper at `BitVec.signExtend WPair.p32_64.hi.n x` (sxB's statement at that spelling, by `sxB x`)
   goes into context before b3's and b15's run, for cond and j. Red first: E3b's text without it.
2. **The outer loop** carries i as `ofInt 32 iv`, 0 ≤ iv ≤ en + 1 at b7, iv < en after it; b7 decided by cases (XP3); b29 by
   srcR_mop with addNsw2 (XP4); its measure (en + 1 − iv). This needs en ≤ 65,535 (MsgLen) at stage 3's top, which DnClaim's
   premises give at X1.
3. **The inner copy loop** (b21 ⇄ b22) by (Ld − dest.addr): dest's movechk probe in b22 gives dest.addr < Ld (XP9's run). j needs
   no value: srcR_mopW at b17 (XP5) and at b21 (not probed).
4. **Splits after the run** by `srcR_iteB (by hinr)`: b3 (two levels), b9, b15 (XP6; E3b's and E15's structure).
5. **Budgets at a measured need** (a seat card, W's w22R form): b23 read 479,859 before its 4 jump discharges, b22
   196,337 before its 1. Either a disclosed `maxHeartbeats` per declaration at the measured need, or b23 cut after its first
   select (a seat card); profile both in S3b's arm before the pin.

## Limits
- A probe: `sorry` closes every jump leaf, so no heartbeat reading includes a jump's discharge, and nothing here is proved.
- Blocks not probed: b0–b2, b4–b6, b8, b10, b12–b14, b16, b18–b21, b24–b31. b21's `chk addNsw j (−1)` is assumed to take
  srcR_mopW as b17's did.

## Disclosed
- My slip: `#count_heartbeats in` placed between a docstring and its `example` (3 parse errors).
- The predicted 2× band in XP11 held at 1.998×: a reading at the edge, not a margin.
