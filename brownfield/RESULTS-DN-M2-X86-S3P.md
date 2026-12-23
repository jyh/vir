# RESULTS-DN-M2-X86-S3P — STATUS-vir row 874, stage 3's PROBE for the agent-written musl fix M2 (scored against pin 01225584)

Scored 2026-12-07 by the 234th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-M2-X86-S3P (pinned before
bf-1030; no addendum). The probe is NOT a result: its examples end in `sorry`. **ASSUMED (B1, T's ONE-REGION rule): end and src
are offsets into base's region within its length.**

## Verdict: 8 of 8 HOLD; the re-price's outer-loop design has both of its halves
bf-1030 (`attempts/DnM2X86S3Probe.lean`): `saltbuild EXIT=0`, 0 errors in both orders, 0 timeouts, 0 home paths. The goals are
read from the log by tools/m2_s3_probe_read.py (the log cut at each example's `sorry` warning, since an audit log prints
`trace_state` bare): logs/m2-s3-probe-read.out.

| id | verdict | evidence |
|---|---|---|
| XM1 | **HOLDS** | EXIT=0; `:L:C: error` 0, `^error:` 0; exactly 5 "declaration uses `sorry`" warnings, at 50:0, 58:0, 74:0, 85:0, 95:0. |
| XM2 | **HOLDS** | E0: 2 goals, both JUMPs into `FatDnM2`, tags 1 and 2 (the clamp's test split unaided). |
| XM3 | **HOLDS** | E11: no error at the two `refine srcR_ite_true/false … sleY …` lines; 1 goal per case, a JUMP at tag 12 (p ≤ j) and at tag 13 (j < p). **b11's compare is decidable at stage 3's state with j a free word**: `sleY` unified with the stepped compare and its `e` was bounded by omega from the frame's region alone. |
| XM4 | **HOLDS** | E13: 2 goals, both JUMPs at tag 26. **The p slot at the jump is the atom `Atom.prim L1.Prim.add [Atom.const (Const.int 0), Atom.const (Const.int (BitVec.signExtend WPair.p32_64.hi.n s_j).toInt)]`**, evaluated at the jump by `rfl` (the state is the old tuple's projections, unnormalised, as at every jRD). So b13's lemma can hand b26 the value `0 + (sext j).toInt`, which sxI rewrites to `j.toInt`, and b11's case gives `j.toInt < p`. |
| XM5 | **HOLDS** | E18: 1 goal, a JUMP at tag 19 (`chk subNsw` by srcR_mopW). |
| XM6 | **HOLDS** | E19: 2 goals, JUMPs at tags 20 and 21 (`chk addNsw j (−1)` by srcR_mopW, the test split). |
| XM7 | **HOLDS** | `sxBP` and `sleY` each `[propext, Classical.choice, Quot.sound]`. |
| XM8 | **HOLDS** | 1 log, bf-1030. |

## What S3b takes from this
1. **b11 is decided by cases with `sleY`** (it goes into the frame file beside sxBP): the pointer path's continuation receives
   `¬ p ≤ j.toInt`.
2. **b13's lemma states its b26 continuation at the value it writes**, `0 + (sext j).toInt` in the stepper's spelling (implicits
   included, a seat card), not at every q as v1.1.2's d15R did; the outer loop then needs one rewrite (sxI, zero_add)
   and b11's fact for `p' < p`.
3. b0, b18 and b19 need nothing new: the generator's existing shapes (an unaided split; srcR_mopW then a split).
4. Unchanged from the re-price: the lexicographic measure at b6, the copy loop with its exit stated for every da' ≥ da₀.

## Limits
- A probe: every jump leaf is `sorry`, so no jump's discharge (and no region premise at a target) is tested here.
- Not probed: b6–b10, b14–b17, b20–b27 (their v1.1.2 twins are proved at S3b), and every heartbeat.
