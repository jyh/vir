# RESULTS — STATUS-vir row 738, the fixed writer's stages 0a + 0b: the HARDENED cares_encode_fixed term and its SAFETY (pinned 39d31a1)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (39d31a1); the objects
(T's print, then tools/mk_cares_fixed_cvj.py), committed before any build (ca41107); bf-507 (green); ADDENDUM 1 and the red
(1743cdc); bf-508 (the red).

**c-ares 1.12.0's writer, translated with unwritten reads FAULTING, is memory-safe at L2.** `FJ.cares_fixed_cvj_safe` is the plain
`cares_fixed_cv_safe` (CS1) plus ONE premise, `hbyte`: every cell of the name's region holds a byte. The writer's 14 poison
statements are stepped by `vrunVJ` with no hand step; the new proof text is 11 one-line byte facts (14 reads) and `hbyte` passed
at seven calls. The price's named risk (a read whose bound is not in context) did not occur: every read's bound was already there.

| id | measured | verdict |
|---|---|---|
| HF1 | TL_cares_encode_fixed_mcvj byte-equal to the scratch print (`cmp` 0): against the plain TL (names normalised) ONE line differs; 0 `FAULT`; 14 statements, 14 loads at −1. | **HOLDS** |
| HF2 | bf-507: `wf_fj`, `fn_fj`, `ok2_fj`, `wf_fj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HF3 | bf-507: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the claim's statement differs from the plain one by exactly the `hbyte` binder (`diff`); `d4` and `cares_fixed_cvj_safe` on [propext, Classical.choice, Quot.sound]; `letIteT` appears 0 times. | **HOLDS** |
| HF4 | bf-507 is the first build and has no error anywhere (the heartbeat risk in d19/d8 did not fire). | **HOLDS** |
| HF5 | bf-508 (audit, d19's `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :154:31** (`Application type mismatch`), as ADDENDUM 1 placed it. | **HOLDS** |
| HF6 | 2 logs (bf-507, bf-508) against the bound 6. `git diff --name-only --diff-filter=MDR 39d31a1^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- One unplanned diagnostic was not needed: the two-form facts at the constant offsets (blocks 0 and 1) covered whichever form the
  stepper met; which one it used is not measured here (bf-495 measured the count's).
- Stages 1–4a of the fixed writer (typed, statics, in range with `vrunRSNJ` over SrcFv's 33 steps, x86) and the 1.11.0 writer are
  not done. 2 logs so far against the fixed writer's 9–14.
