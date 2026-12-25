# DESIGN — STATUS-vir row 599: the link between sum_copy's alloc term and its frame term (DESIGN-ALLOC §3's optional step)

Pinned 2026-12-02 by the 134th vir head on local branch `brownfield-layer`, before any Lean for it. No build. Taken ahead of row
598 because 598 waits on stage 4 (row 596), whose builds wait on the fleet lock, and this design waits on nothing.

## 1. The trust step, stated exactly (DESIGN-ALLOC §3, the third limit)
- T translates sum_copy two ways. The DEFAULT term (`tl_sum_copy p n`, TL_sum_copy.lean) allocates buf (`alloc 16`) and frees it
  before `ret`. The FRAME term (`eSf' pb p n`, row 593's `--frame-cap`) takes buf as a caller region pb and drops the free.
- The x86 chain (rows 594–596) is about the FRAME term. The L2 proofs Green, GreenStep, GreenP and TLGreen2's `greenL` are about
  the DEFAULT term. Nothing proved connects the two: "the frame term is the program" is T's word.
- What each side proves, read from the statements (GreenSumCopyFcv.lean:216, TLGreen2.lean:72):
  - `greenL`: `Triple (RegionAt p L f) (raiseT (tl_sum_copy p n)) (PostL p L f (min n 16))`;
  - `greenF`: `Triple (RegionAt p L f ∗ RegionAt pb 16 g) (eSf' pb p n) (PostF p pb L f (min n 16))`;
  - both have the hypotheses hn1, hn2, hL, hf (BF5's contract), and both posts fix the value to `b32 (sumTo f p (min n 16))`.

## 2. Two arms
**(V) Value equivalence from ONE store.**
- L2's frame rule (VIRL2/Logic.lean `frame`, no side condition) gives
  `Triple (RegionAt p L f ∗ RegionAt pb 16 g) (raiseT (tl_sum_copy p n)) (fun v => PostL … v ∗ RegionAt pb 16 g)` from greenL.
- So the two terms start from the SAME precondition. From any store σ ⊨ `RegionAt p L f ∗ RegionAt pb 16 g` with any frame σf:
  - neither faults;
  - every `ret` of either returns `b32 (sumTo f p (min n 16))`, so the two return the same value;
  - both leave src's cells unchanged. The alloc term also leaves pb's 16 cells unchanged, and the frame term leaves some bytes
    there.
- Statement: `alloc_frame_value`, a conjunction of the two triples at one precondition, plus a corollary on the values.
- Price: one file (≤ 50 lines), 1–2 builds, no new rule. Its proof is `frame` and the two triples.
- What it buys: under BF5's contract, the program T emits by default and the program the x86 chain proves return the same value
  from the same store, and neither faults. The x86 claim's VALUE is then the default term's value, not only the frame term's.
- What it does NOT buy:
  - outside BF5's contract it says nothing. The x86 claim assumes the contract too;
  - it is partial: "if both return";
  - it states no step-by-step correspondence. The frame term writes into pb, where the alloc term writes into a fresh region.

**(S) Run-level refinement:** the alloc run refines the frame run, given a fresh disjoint frame, which is DESIGN-ALLOC's
wording.
- It needs a relation between configurations of two DIFFERENT terms: a 3-index letE shift, block 0's alloc and block 6's free.
  The relation is the alloc term's fresh base renamed to pb, with the frame's cells related.
- No template for a relational simulation between two T terms exists in this tree.
- Price: unmeasured, so estimated by the stage-3 walks (strlcpy's SrcInRange took 6 builds for one term) times two terms plus a
  relation: about 15–40 builds.
- Over V it buys behaviour outside BF5's contract, and a step correspondence. The x86 claim uses neither.

## 3. Recommendation
- **(V) now**, as a branch: internal and reversible. It closes the value half of the trust step at the contract the x86 claim
  already assumes, for about 2 builds.
- **(S) stays priced and unbuilt.** It is the route if a reader of the x86 claim needs behaviour outside the contract.
- Order: PREDICTIONS-ALLOC-LINK pinned with V's statement, then the file, then one build. V's build goes on the lock after stage
  3's. It never goes ahead of an O95 item.

## What would show this design wrong
- `frame` does not apply to greenL as stated (a side condition on the term or the store);
- greenL's and greenF's hypotheses differ in some way not visible in their statements;
- V needs a new rule or an edit to an existing file.
