# PREDICTIONS — STATUS-vir row 599, arm (V) of DESIGN-ALLOC-LINK: sum_copy's alloc term and frame term from ONE store

Pinned 2026-12-02 by the 134th vir head on local branch `brownfield-layer`, BEFORE Brownfield/AllocLinkSf.lean exists and before
any build for it. The design is 277d154.

## The object (to be written after this pin)
- **Brownfield/AllocLinkSf.lean** (namespace `Brownfield.SFL`), imports TLGreen2 and GreenSumCopyFcv:
  - `alloc_frame_triples`: under BF5's contract (hn1, hn2, hL, hf), the two triples hold at the ONE precondition
    `RegionAt p L f ∗ RegionAt pb 16 g`. The default term's is `frame (RegionAt pb 16 g) (greenL …)`; the frame term's is
    `SF.greenF …`. Its proof is that pair, one term and no tactic;
  - `alloc_frame_value`: from one store σ ⊨ that precondition, with any frame σf, any `ret a₁` of the default term and any
    `ret a₂` of the frame term each evaluate to `b32 (sumTo f p (min n 16))`.
- **tools/mk_alloc_link_red.py** writes the red: attempts/AllocLinkSfMut.lean, with the default term's `frame (RegionAt pb 16 g)`
  application removed (greenL alone).

## Predictions
| id | prediction |
|---|---|
| AL1 | `alloc_frame_triples` is GREEN on [propext, Classical.choice, Quot.sound] at most, by the pair term with no tactic. **`frame` applies to greenL as stated**: no side condition on the term or the store. |
| AL2 | `alloc_frame_value` is GREEN on the same axioms. Its hypotheses are BF5's four, the one store (hP, hd, hwf) and the two runs. **No hypothesis names g's contents or the alloc term's fresh base.** No new rule. |
| AL3 | **Budget:** AllocLinkSf ≤ 50 lines; 1 green build plus 1 red (audit), at `ticket P2` on committed sources; 0 edits to existing files. |
| AL4 | **The pinned red** (one application removed): ONE error, at `alloc_frame_triples`'s pair. It is a type mismatch: greenL's precondition `RegionAt p L f` is not the shared one. So the frame rule is what puts the two terms on one store. `alloc_frame_value` adds 0 errors of its own. |

**What would show this file wrong:** a side condition on `frame`; a hypothesis beyond AL2's; any axiom beyond the three; the red at
another site or with another count; this file edited after AllocLinkSf.lean exists.
