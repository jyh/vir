# PREDICTIONS — STATUS-vir row 585, stage 3: strlcpy's SrcInRange (crc32's row 573 stages 2–3), with STORES and a DATA-BOUNDED loop

Pinned 2026-12-02 by the 130th vir head on local branch `brownfield-layer`, after stage 2 (bf-260 green), BEFORE any Lean for this
stage exists and before any build for it.

## Why crc32's route does not carry as is (read from SrcR.lean and the term)
- SrcR's rules are READ-ONLY (crc32 has no store). `vstepR` has no store rule, and its `ite` rules DECIDE the branch from context
  facts. strlcpy branches on LOADED bytes in 2 places (the copy loop's zero test, block 3; the scan's test, block 12).
- `srcR_ld` proves the continuation for EVERY int and drops the fact that the load succeeded. crc32's loops are bounded by a counter.
  strlcpy's scan (blocks 12–14) is bounded only by meeting a zero byte. The triple proof bounds it by `hnul`'s witness, a fact about
  cell VALUES. SrcInRange quantifies over every store, so no value fact is available. **The offset bound must come from the
  loads' success:** `Store.load p i σ = some n` ⇒ 0 ≤ i < R(p) (Store.lean:56).

## The object
- **Brownfield/S2B/SrcRS.lean, generic (namespace `Brownfield.SRS`):**
  - `load_bound` and `store_R` (a store keeps R);
  - `srcR_ldR`: a load, with its continuation proved under the region bound of its index, for a FIXED region map R with σ.R = R;
  - `srcR_stR`: a store; the continuation holds on every σ' with σ'.R = R;
  - `srcR_iteB`: an ite whose two arms are both in range, for a branch on data;
  - `vstepRS`/`vrunRS`: vstepR's alternatives in order, with srcR_ld replaced by srcR_ldR (`by assumption` for σ.R = R and
    R(p) = m), plus srcR_stR, and srcR_iteB LAST (after the deciding ite rules).
- **Brownfield/S2B/SrcSv.lean:** block lemmas over stage 0b's `FatSv`, on GreenStrlcpyCv1/2's skeleton (the same blocks, hand-offs
  and inductions). The invariant drops NoZ, hnul and dst's contents. It keeps the count (o + nl = ds) and adds 0 ≤ o ≤ Ls for the
  src offset, on every σ with σ.R = R. The claim:
  `strlcpy_cv_srcInRange (d s dsize : Int) (Ls : Nat) (σ : Store) (hs : σ.R.lookup s = some Ls) (hLs : Ls ≤ 2^60)
  (hds : (BitVec.ofInt 64 dsize).toNat ≤ 2^60) : SrcInRange (SV.eSv' d s dsize, σ)`.
- **Brownfield/S2B/SrcTypedSv.lean:** `sv_srcInRange_typed`, onto the typed instance by the generic `ST.srcInRange_transfer` and
  stage 2's link.

## Predictions
| id | prediction |
|---|---|
| SR1 | **The generic rules hold.** load_bound, store_R, srcR_ldR, srcR_stR and srcR_iteB are on the three axioms at most. The store and load rules are srcR_ld's proof with the op fact KEPT, not discarded. |
| SR2 | **The claim is GREEN** on the three axioms with exactly the hypotheses above. That means **no hypothesis on dst's region, no zero byte and no cell value**. dst's offsets are bounded by the count; src's by the loads' success. |
| SR3 | **The skeleton carries.** SrcSv's lemmas enter the same blocks in the same order as GreenStrlcpyCv1/2's s2, s0, y8, y12, y15: the copy loop by induction on the count, the scan by strong induction on (Ls − o).toNat. |
| SR4 | `sv_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's `sv_frag_eSv'`, `sv_frag_typed` and `sv_lowerT_link`. No ⟶₂ lemma about strlcpy is added. |
| SR5 | **Budget:** SrcRS ≤ 120 lines, SrcSv ≤ 220, SrcTypedSv ≤ 25; **≤ 8 builds** at P2 on committed sources (new rules and new walks). A block walk over 200,000 heartbeats is CUT as crc32's s4/s4b was, never given a raised limit. |

**What would show this file wrong:**
- a block that needs a cell VALUE to stay in range;
- a decided `ite` falling through to srcR_iteB and failing on its infeasible arm;
- a hypothesis beyond SR2's;
- any axiom beyond the three;
- a row edited after SrcRS exists.
