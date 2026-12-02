# PREDICTIONS — STATUS-vir row 586, stage 3: D6's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, BEFORE any of the files below exists. It is CONDITIONAL
on stages 0b and 2 going green, as PREDICTIONS-SUDO-D6-STATICS is. Stage 3 is the costly stage (row 585: 6 runs and two wrong
diagnoses, RESULTS-STRLCPY-SRC). This pin applies its lessons from the first draft: one block per declaration, the jump states read
from T's own term (a scratch block map, `blocks_d6.py`, over `translate(…, capvar)`), and no single-step theory before a measurement.

## What the block map shows (T's term, read before this pin)
- **State:** (tag, sz, kk, sa, ka, t, o, r, CAP_user_args, CAP_from, fl, 0). t is to's offset into user_args, and o is from.addr's
  offset into from.
- **15 loads, 8 stores, 3 `.prim .not` conditions** (blocks 1, 3 and 5), 6 data conditions that are `.var`s (blocks 4, 6, 7, 8, 10
  and 13, constants after substitution), and the movechk guards `eq [o+1, 0]` / `eq [t+1, 0]` / `eq [t−1, 0]` (prims).
- **Every increment of t comes with an increment of o.** Block 12 does (t+1, o+1). Block 15 does t+1, and block 16 then does o+1.
  Block 9 does o+1 only. Block 17 does t−1. So **0 ≤ t ≤ o ≤ Lf** holds at blocks 1 and 3 from from's loads alone.
- **ONE measure bounds both loops.** Every pass of the outer loop goes through block 3's load of from[o] (which succeeds only at
  o < Lf) and then block 16's o+1. So the outer loop is a strong induction on (Lf − o).toNat, like the inner one, and block 1's
  `k.addr = 0` test need not be DECIDED.

## The object
- **`Brownfield/S2B/SrcRN.lean`** (new, generic, namespace `Brownfield.SRN`). It holds two things:
  - `inR_not_const (c : Const) : Atom.InR₂ (.prim .not [.const c])`, proved once for a FREE c, so no payload is ever simplified;
  - the stepper `vstepRSN`/`vrunRSN`: vstepRSB with `srcR_iteB (inR_not_const _)` placed right after its constant-split rule and
    BEFORE the deciding rules. A negated data test is SPLIT, never decided.
  It is needed because vstepRS and vstepRSB meet a `.prim .not [.const …]` condition in one of two ways: by `hinr`'s simp over the
  loaded byte's Bool payload (the bf-262/263 timeout class), or by no rule at all. **SrcRS is not edited.**
- **`Brownfield/S2B/SrcUv.lean`** (namespace `Brownfield.SRCU`):
  - `SRUv R ua fr n …` (block n's entry is in range on every σ with σ.R = R), `goR`, `goRR` and `jR` over `FatUv`;
  - ONE declaration per block: y18R, y11R, y14R, y17R, y16R, y15R, y13R, y12R, y10R, y9R, y8R, y7R, y6R, y5R, y4R and y3R′. Each
    takes its successors as hypotheses and is walked by `vrunRSN`;
  - the inner loop at block 3 by strong induction on (Lf − o).toNat, with its exit (block 13) as a hypothesis;
  - the outer loop at block 1 by strong induction on (Lf − o).toNat;
  - y0R, and **`unesc_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedUv.lean`**: `uv_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage 2's
  `uv_frag_eUv'`, `uv_frag_typed` and `uv_lowerT_link`.

## The claim
`unesc_cv_srcInRange (ua fr size k : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
SrcInRange (UV.eUv' ua size fr k, σ)`.

## Predictions
| id | prediction |
|---|---|
| UR1 | **The new rule holds:** `inR_not_const` is on the three axioms at most, by `cases c` and no lemma about any payload. |
| UR2 | **The claim is GREEN with exactly the hypotheses above.** That means **no user_args region, no size bound, no Args, no zero byte and no cell value**. That is FEWER hypotheses than strlcpy's (which needed `dsize ≤ 2⁶⁰`), because t is bounded by o, not by the room checks. The room checks (blocks 10 and 13) are split. |
| UR3 | **One block per declaration, and every negated test split.** No declaration walks two blocks' memory ops. Blocks 1, 3 and 5 are split by the new rule, and no `.prim .not` is decided anywhere. The movechk guards are decided from `0 ≤ o` / `0 ≤ t` in context, as in strlcpy. |
| UR4 | `uv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about D6 is added. |
| UR5 | **Budget:** SrcRN ≤ 60 lines, SrcUv ≤ 320, SrcTypedUv ≤ 25. **≤ 6 builds** at P2 on committed sources. A walk over 200,000 heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ (the error line and the block's code from the map), and a heartbeat red gets a `#count_heartbeats` probe before a theory. |
| UR6 | **0 edits to existing files** (SrcRS, SrcR, the steppers, the D6 sources and stages 0b–2 included). The stage only adds files. |

## What would show this file wrong
- a block that needs a cell VALUE, a room-check fact or Args to stay in range;
- the invariant t ≤ o failing at a hand-off (a t increment with no o increment that I misread from the map);
- a negated test that has to be DECIDED for the measure;
- a hypothesis beyond UR2's;
- any axiom beyond the three;
- a raised heartbeat limit;
- this file edited after SrcUv exists, except a dated addendum for a red at stage 0b or 2.
