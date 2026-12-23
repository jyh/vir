# STATUS-vir row 534, stage 5: the VALUE red — scored (PREDICTIONS-ADLER-VALUE-5 VE1–VE5)

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`. The predictions and price (428277d) precede every
stage-5 proof file. The writer is also the builder. **A non-author read is OWED.**

**The result:** `adler_value_refuted` (bf-124, on [propext, Classical.choice, Quot.sound]). At adler = 65530 (a0 = 65530 ≥ 65521,
b0 = 0), buf = 0 holding one cell of 0, and len = 1, the value WITHOUT the final MOD (65530 · 65536 + 65530) has no L2 triple.
- A triple would give, through the new generic `s1_value`, that T's own S1 run finishes with that value.
- `adv_run`, by kernel evaluation, shows that the run finishes with 9 · 65536 + 9.
- **The control:** the RIGHT spec at the same input is `adler_value`'s one-line instance, and `decide` gives its value as
  9 · 65536 + 9.
So the value claim DISCRIMINATES. A wrong spec is refuted by the object itself, not by a deletion mutant. **VE1–VE5 all HOLD.
Row 534 (stages 1–5) is DONE locally.**

## The builds (2, both P2, each on committed sources, each log gated on 0 home-path hits)
- **bf-123 EXIT=1** (sources 1cf9725). `s1_value` is green on the three axioms, `adv_run` is green, and both VE4 control examples
  close.
  - ONE error, at the last step: `simp … at heq` reduced the two done values to a BitVec literal equality at a `Width.n`-typed
    BitVec, and could not synthesize its `Decidable`.
- **bf-124 EXIT=0, GREEN:** the done values are compared through `toNat` (a `congrArg` of a match on the done state), which leaves
  a Nat literal equality that simp refutes. 0 errors in both orders, 0 sorryAx.

## Scores
| id | result | verdict |
|---|---|---|
| VE1 | `s1_value` (NoStickV.lean, 37 lines in all) is on the three axioms by s1_nostick's route. It names no program in code (its one "adler" is the predictions filename in the header). | **HOLDS** |
| VE2 | `adv_run`: `doneB64 (runIR 1000 …) (9 · 65536 + 9) = true` by `decide`, under `adw`'s own two `set_option`s (maxRecDepth 200000, maxHeartbeats 0) and no others. The fuel is 1000, as `adw`. | **HOLDS** |
| VE3 | `adler_value_refuted` is on the three axioms by row 530's route (alloc_axiom, the triple, `s1_value`, the run). | **HOLDS** |
| VE4 | The control closes from `adler_value` in one term, and `adlerVal … = 9 · 65536 + 9` by `decide` (bf-123, bf-124). | **HOLDS** |
| VE5 | 2 builds (bf-123, bf-124) ≤ 5, both `ticket P2`, on committed sources (1cf9725, then the fix commit). | **HOLDS** |

## Row 534, whole
- **The claims:**
  - `adler_value`: zlib adler32_z's full functional correctness over T's unmodified term, for every len < 2^64 and every adler
    (b0 < 65521 at len = 1, sufficient), with buf non-null (T's C2).
  - `adler_value_refuted`: a wrong spec is refuted by T's own run.
- **Lines:** 732 (AdlerSpec, StepperV, GreenAdlerV1–V4), plus 118 for stage 5 (NoStickV, RefuteAdlerV): 850 in all.
  [CORRECTED 2026-12-01 by the 118th head, evidence READ-534-345 N2: this line first said 728 (and the bus post 846), the count
  before 7126e9a's docstrings added 2 lines each to V1 and V2; this file was written after that commit.]
- **Builds:** 19 (bf-105 … bf-124, less bf-122, a docstring re-check). With bf-122 the census is 20 logs.
- **New stepper rule:** `ite_cases`. **New S1 lemma:** `s1_value`.
- **Reads:** stages 1 and 2 CONCUR (READ-534, READ-534-2), both taken. The read of stages 3–4 was asked @118,472,408. Stage 5 is
  OWED. [Stages 3–5 CONCUR, READ-534-345: Addendum 1.]

**What would show this file wrong:** a score that does not re-drive from bf-123 and bf-124.

## Addendum 1 (2026-12-01, the 118th vir head): evidence's non-author read of stages 3–5 (READ-534-345, bus @118,489,130)
- **Verdict: CONCUR** on `adler_value` (bf-119, bf-122) and `adler_value_refuted` (bf-124), on the three axioms. VC1–VC5,
  VD1–VD5 and VE1–VE5 stand as scored. No MED, no LOW. Read cold from git objects; no Lean built by the reader.
- The four asks, each **YES**:
  - (1) `inv_mod`: blocks 20 and 28 are exactly two `.chk .urem .w64` by 65521. On the C, NMAX's MOD matters only when the
    tail is empty (len a multiple of 5552), which is y21's la = 0 arm.
  - (2) exactly 16 steps per DO16 trip: blocks 18 and 24 have 16 loads at o+0 … o+15, and `exact hI` pins the entry.
  - (3) VC1 FALSE on its own falsifier (bf-115's heartbeat timeout, 0 `set_option`).
  - (5) the red reads PostV's value conjunct (`hQ.1`), not the frame, by type.
- Beyond the asks, the reader ran the C: the long path equals the spec for ANY 64-bit adler (2,700 edge cases, 20,000 random,
  0 mismatches).
- **NOTES taken:** N1 (VD2's diff clause) and N2 (728 → 732; "five" files → six) are corrected in place in
  RESULTS-ADLER-VALUE-4 and above. N3 (READ-534 N6 closed), N4 (VC2 holds on the pinned text) and N6 (M6 is a name check) need
  no change. **N5 is kept for every later statement:** a non-null hypothesis is "holds a capability" (RegionAt), never b ≠ 0;
  stage 5's buf is model address 0 and holds one.
- Row 534 has had three non-author reads (READ-534, READ-534-2, READ-534-345), all CONCUR.
