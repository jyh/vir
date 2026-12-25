# PREDICTIONS — STATUS-vir row 722 cares_count stage 3: cares_count's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-04 by the 170th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage is drafted (in scratch
or in the tree) and before any build for it. Stages 0a, 0b, 1 and 2 are green (RESULTS-CARES-COUNT-CV0, -CV, -TYPED, -STATICS).
The size function's stage 3 (PREDICTIONS-CARES-SIZE-SRC, SrcZv) and p1's (PREDICTIONS-SUDO-P1-SRC, SrcUp) are the templates, with
their practices: one block per declaration, jump states read from T's own term before writing, no single-step theory before a
measurement.

## What the block map shows (`python3 -I tools/block_map.py object-CARES/cares_count.O0.ll --layer --no-default --movechk
## --cap-var --all-ops`, read before this pin; its SUMMARY line: blocks=11 loads=7 stores=0 m=16 not_conditions=4)
- **State:** (tag, len, p, CAP_name, 0), which is `CK.sK k ln p name`: len a `bits 32` word, p an Int offset into name.
- Block 0: jump to block 1 at len = 1, p = 0. Block 1: load name[p], NEGATED test: block 2 or block 7. Block 2: load name[p], a data
  test (`== '\\'`, a `.var`): block 3 or block 5. Block 3: load name[p + 1], NEGATED test: block 4 or block 5. Block 4: the movechk
  guard `eq[p + 1, 0]`, its probe load at (p + 1) − 1, then block 5 at p + 1. Block 5: `len++` (`chk addNsw .w32`), then block 6.
  Block 6: the guard `eq[p + 1, 0]`, its probe at (p + 1) − 1, then block 1 at p + 1. Block 7: load name[0], NEGATED test: block 8
  or block 10. Block 8: load name[p + (−1)], NEGATED test: block 9 or block 10. Block 9: `len++` (`chk addNsw .w32`), then block
  10. Block 10 (the default): `ret len`.
- **Every Int atom is p, p + 1, (p + 1) − 1 or p + (−1):** in range from 0 ≤ p ≤ Ln and Ln ≤ 2⁶⁰. len is never read as an Int.
- **One measure, (Ln − p).toNat,** bounds the one loop: every pass loads name[p] at block 1 (so p < Ln) and returns to block 1
  at p' + 1 for some p' ≥ p (block 6; p' = p + 1 after block 4's escape step, which loaded name[p + 1] at block 3, so p' < Ln).

## The obstacle, and the design taken (a fork; bank 169's sketch is the fallback)
Blocks 5 and 9 are `chk addNsw .w32` on a SYMBOLIC len. `srcR_mop rfl rfl` steps an op only when its answer computes by `rfl`,
and whether a checked add overflows depends on the word, so `vstepRSN` cannot step either block.
- **Arm A (bank 169's sketch, UNMEASURED):** carry the exact count, len = ofNat 32 c with the invariant c ≤ p + 1, step each add by
  the source's `add1_32` move. It needs **Ln ≤ 2³⁰** (c + 1 < 2³¹), so the claim's bound is not the size function's, and stage 4
  must carry that bound as a hypothesis Placed does not give.
- **Arm B (TAKEN):** one NEW generic rule, `srcR_mopW`: a layer op whose result type is `bits w` is in range when its arguments
  are and its continuation is in range at EVERY word. If the op fails (the overflow), the configuration has no step, and a stuck
  configuration is in range when its head is; if it answers, `MOp.apply_ty` makes the answer a `bits w` word. len is erased; the
  claim's bound stays **Ln ≤ 2⁶⁰**, the size function's and D6's/p1's, and stage 4 needs no new hypothesis.
- **Why B:** the published claim is stronger (2⁶⁰, no count invariant), the block lemmas are simpler (no c), and stage 4 keeps
  X86Zv's shape. The cost is one generic lemma, proved once from two existing L2 facts. If B fails at its rule, Arm A is taken
  under a dated addendum here, never by editing this table.

## The object
- **`Brownfield/S2B/SrcRW.lean`** (new, generic, namespace `Brownfield.SRW`): `srcR_mopW`, and two controls on its axis:
  `ctl_add_fails` (at the word 2³¹ − 1, `(MOp.chk .addNsw .w32).apply […, 1] = none`: the failing case is real, so no
  `srcR_mop` step exists there) and an example proving that stuck configuration in range BY `srcR_mopW`. No program is named.
- **`Brownfield/S2B/SrcKv.lean`** (namespace `Brownfield.SRCK`, new): `SRK R name k ln p`, `goR`, `goRR` (into `CK.dRetK` by stage
  0b's `kv_default`) and `jR` over `KV.FatKv`; ONE declaration per block: k10R, k9R, k8R, k7R, k6R, k5R, k4R, k3R, k2R, k1B, k0R;
  the loop k1R by strong induction on (Ln − p).toNat, assembled in term mode; then **`cares_count_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedKv.lean`**: `kv_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage 2's
  `kv_frag_eKv'`, `kv_frag_typed` and `kv_lowerT_link`.

## The claim
`cares_count_cv_srcInRange (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
SrcInRange (KV.eKv' name, σ)`, the size function's hypotheses exactly. The 2⁶⁰ bound keeps p + 1 in range (a proof convenience,
as in D6, p1 and the size function).

## Predictions
| id | prediction |
|---|---|
| KR1 | **The new rule holds:** `srcR_mopW` is on the three axioms at most, from `MOp.apply_ty` and `Const.asBits_of_ty`, with no fact about any operator's success. `ctl_add_fails` is proved by `decide`; the stuck example by `srcR_mopW` and `srcR_ret`. |
| KR2 | **The claim is GREEN with exactly `hf` and `hLn`:** no cell value, no NoZ, no zero byte, and NO count bound (the value claim's cntK < 2³¹ is not needed). In-range holds on every input, including a region with no zero byte (that run sticks at the load past Ln) and a count that overflows (that run sticks at block 5 or 9). |
| KR3 | **One block per declaration, every test split or decided as the map says:** the four negated tests (blocks 1, 3, 7, 8) are split by `inR_not_const`, block 2's data test by the constant split; the movechk guards (blocks 4, 6) are DECIDED from `0 ≤ p`; blocks 5 and 9 are stepped by `srcR_mopW`; every other op by `vrunRSN`. Block 8's `p + (−1)` index is closed by `hinr` (no chain lemma matches −1; its simp fallback, from `0 ≤ p`, `p < Ln` and Ln ≤ 2⁶⁰). |
| KR4 | `kv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about cares_count is added. |
| KR5 | **Budget:** ≤ 3 builds at P2 on committed sources. SrcRW ≤ 60 lines, SrcKv ≤ 220, SrcTypedKv ≤ 25. A walk over 200,000 heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ (the error line and the block's code from the map). |
| KR6 | **0 edits to existing files** (SrcR, SrcRS, SrcRN, the steppers, stages 0a–2 included). The stage only adds files. Every printed lemma is within `[propext, Classical.choice, Quot.sound]`. |
| KR7 | **One measure:** k1R closes by (Ln − p).toNat alone; no second loop lemma and no invariant beyond 0 ≤ p ≤ Ln. |

Build: `PRIO=P2 ./logged-build.sh bf-429 Brownfield.S2B.SrcTypedKv` on committed sources.

## What would show this file wrong
- `srcR_mopW` needing a fact about the op's success, or failing at a fresh word (the result type not `bits w`);
- a block that needs a cell value, NoZ, a zero byte or a count bound to stay in range;
- the measure failing at block 6's hand-off, or block 4's step leaving p + 1 ≥ Ln;
- a negated test that has to be DECIDED, or a movechk guard that has to be split;
- a hypothesis beyond KR2's, or any axiom beyond the three; a raised heartbeat limit;
- this file edited after SrcKv is committed, except a dated addendum.
