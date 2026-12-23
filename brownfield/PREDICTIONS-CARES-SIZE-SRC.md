# PREDICTIONS — STATUS-vir row 722, stage 3: cares_size_fixed's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage is drafted (in scratch
or in the tree) and before any build for it. Stages 0b, 1 and 2 are green (RESULTS-CARES-SIZE-CV, -TYPED, -STATICS). Row 705's
stage 3 (PREDICTIONS-SUDO-P1-SRC, SrcUp) and row 586's (D6, green at its first build) are the template, with their practices: one
block per declaration, jump states read from T's own term before writing, no single-step theory before a measurement.

## What the block map shows (`python3 -I tools/block_map.py object-CARES/cares_size_fixed.O0.ll --layer --no-default --movechk
## --cap-var --all-ops`, read before this pin)
- **State:** (tag, n, CAP_name, 0), which is `CZ.sZ k n name`; n is a `bits 64` counter (strlen's `n`), NOT an Int offset in the
  state (p1's t and o were). **4 blocks** (0–2 tested, 3 the default). **1 load, 0 stores, 5 `.m` ops, 1 `.prim .not` condition.**
- Block 0: jump to block 1 at n = 0. Block 1: `toIntS n`, the letE binding the cap, the load at `0 + toIntS n`, `ofInt 8`,
  `cmp eq 8` against 0, then `ite not[…]`: block 2 or block 3. Block 2: `n + 1`, back to block 1. Block 3: `ret (n + 2)`.
- **The load's index is `toIntS n`, a bits value read as an Int.** So the walk steps block 1's `toIntS` by the source's own
  explicit move (GreenCaresSizeV's z1: `toIntS64` at n = ofInt 64 c, 0 ≤ c, c < 2^63), which makes the offset the Int `c`
  rather than `(ofInt 64 c).toInt`; the load's success (`srcR_ldR`) then gives `0 ≤ 0 + c` and `0 + c < Ln` in context.
- **One measure, (Ln − c).toNat,** bounds the one loop: every pass loads name[c] at block 1 (c < Ln) before block 2 adds 1.
  Block 2's `n + 1` at n = ofInt 64 c is `ofInt 64 (c + 1)` by the source's `rw [BitVec.ofInt_add]; rfl`.

## The object
- **SrcRN, SrcR, SrcRS and every stepper are reused UNCHANGED.**
- **`Brownfield/S2B/SrcZv.lean`** (namespace `Brownfield.SRCZ`, a new namespace): `SRZ R name k n`, `goR`, `goRR` (into the
  source's `dRetZ` by stage 0b's `zv_default`) and `jR` over `FatZv`; ONE declaration per block: z3R (the default), z2R, z1B,
  z0R; the loop z1R by strong induction on (Ln − c).toNat, assembled in term mode; then **`cares_size_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedZv.lean`**: `zv_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage 2's
  `zv_frag_eZv'`, `zv_frag_typed` and `zv_lowerT_link`.

## The claim
`cares_size_cv_srcInRange (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
SrcInRange (ZV.eZv' name, σ)`. These are D6's and p1's hypotheses, with name's region in from's place. The 2⁶⁰ bound keeps
c + 1 inside `toIntS64`'s range on every pass (a proof convenience, as in D6 and p1; it is not a claim that a longer region is out
of range).

## Predictions
| id | prediction |
|---|---|
| ZR1 | **No new rule:** SrcRN, SrcR, SrcRS and every stepper are reused unchanged. |
| ZR2 | **The claim is GREEN with exactly the hypotheses above:** no cell value, no NoZ and no zero byte. In-range holds on every input, including a region with no zero byte (that run sticks at the load past Ln, and a stuck run is in range). |
| ZR3 | **One block per declaration, and the negated test split.** Block 1's `not[…]` is split by `inR_not_const`, never decided. Block 1's `toIntS` is the explicit `toIntS64` step; every other op is `vrunRSN`'s. |
| ZR4 | `zv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about cares_size_fixed is added. |
| ZR5 | **Budget:** ≤ 3 builds at P2 on committed sources (D6's stage 3: 1). SrcZv ≤ 120 lines, SrcTypedZv ≤ 25. A walk over 200,000 heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ (the error line and the block's code from the map). |
| ZR6 | **0 edits to existing files.** The stage only adds files. Every printed lemma is within `[propext, Classical.choice, Quot.sound]`. |

Build: `PRIO=P2 ./logged-build.sh bf-419 Brownfield.S2B.SrcTypedZv` on committed sources.

## What would show this file wrong
- a block that needs a cell value, NoZ or a zero byte to stay in range;
- the measure failing at block 2's hand-off (n + 1 not ofInt 64 (c + 1) at the jump);
- a negated test that has to be DECIDED;
- a hypothesis beyond ZR2's, or any axiom beyond the three; a raised heartbeat limit;
- this file edited after SrcZv is committed, except a dated addendum.
