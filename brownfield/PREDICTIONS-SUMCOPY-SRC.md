# PREDICTIONS — STATUS-vir row 596, stage 3: sum_copy's SrcInRange over its frame-cap term (strlcpy's row 585 stage 3)

Pinned 2026-12-02 by the 134th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage exists and before any
build for it. Stage 0b is scored (RESULTS-SUMCOPY-CV, a3edbe9). Stage 2 is pinned (2a57366) and its build bf-312 is QUEUED, not
yet scored. SC4's file imports stage 2's TransferSf, so a red in stage 2 reds SC4 too; this pin says so in advance.

## What the term asks of SrcInRange (read before writing this file)
These facts were read from T's term and from `NoOvfSrcB.lean` by command, not recalled:
- block_map (`--layer --cap-var --frame-cap --no-default`, object/sum_copy.O0.ll): 7 blocks, 2 loads, 1 store, 14 `.m`, no moving
  slot.
- `grep -oE` over Brownfield/TL_sum_copy_fcv.lean finds the prims: `.prim .add` 3 and `.prim .eq` 6, and nothing else.
- `Tm.HeadInR` asks only that every `.prim` sub-atom that evaluates gives an in-range INT (`Atom.inR₂`). A `.const`, a var and a
  `.m` result are `True`.
- **So the only int results the run can produce are the three address adds `.prim .add [0, var]`.** Each var is a
  `.m (.toIntS .w64)` result, and that is in [−2⁶³, 2⁶³) for EVERY 64-bit word (`inR_toIntW`, `inR_zadd_toInt`). The six `.eq`
  are bools on tag constants 0..6.
- strlcpy needed a region fact because its offsets are int-valued MOVING slots, which a counter grows. sum_copy has none.
- **The only facts its walk needs are the two `chk .addNsw .w32`** (i + 1, and s + byte). `srcR_mop` needs the op's result to
  exist. Both come from the counter invariant alone:
  - i < m, by the decided compare; m ≤ 16;
  - each byte is the `zext` of an 8-bit word, so it is ≤ 255 whatever the cell held. So s ≤ 255·i ≤ 4080.

## The object (to be written after this pin)
- **Brownfield/S2B/SrcSf.lean** (namespace `Brownfield.SRCF`): block lemmas over stage 0b's `FatF` and `stL`, on greenF's skeleton.
  It has the same blocks and the loop by induction on k = (m − i).toNat (loopF's measure). The invariant drops f, g, L and every
  cell value: 0 ≤ i ≤ m ≤ 16 and 0 ≤ s ≤ 255·i. Plus `sf_chain` and `sf_default`: sum_copy's dispatcher as `chain 0 …` and its
  default block, each by `rfl`, as GreenStrlcpyCv1's sv_chain and sv_default.
  The claim: `sf_srcInRange (pb p n : Int) (σ : Store) : SrcInRange (SF.eSf' pb p n, σ)`.
- **Brownfield/S2B/SrcTypedSf.lean:** `sf_srcInRange_typed`, onto the typed instance `instL 0 [cap pb, cap p] (eTyF n)` by
  `ST.srcInRange_transfer` and stage 2's three link lemmas.

## Predictions
| id | prediction |
|---|---|
| SC1 | **The claim has NO HYPOTHESIS:** no region lookup (neither src's nor the frame's), no bound on n, no cell value. It is green on [propext, Classical.choice, Quot.sound] at most. **This revises STATUS row 596's "both regions' lookups in σ"**, which was strlcpy's template carried over unread. |
| SC2 | **No new generic rule:** SrcR.lean and SrcRS.lean are unchanged (0 lines). Both loads go through the FORGETFUL `srcR_ld`, because no region fact is in context, and the frame's load-back is any int. The store goes through `srcR_stR` with R := σ.R. The two `addNsw` steps are `srcR_mop` with TLOps' `addNsw32`, as greenF's are `mopR`. |
| SC3 | **The skeleton carries:** SrcSf's lemmas take the blocks greenF takes (entry → 0 → 1 or 2 → 3 → 4 → 5 → 3 … → 6), and the loop is proved by induction on (m − i).toNat with loopF's counter facts. The case m < 0 (n < 0, a zero-trip loop) is split off before the loop, as greenF's fromTag3F does. |
| SC4 | `sf_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's `sf_frag_eSf'`, `sf_frag_typed` and `sf_lowerT_link`. No ⟶₂ lemma about sum_copy is added. |
| SC5 | **Budget:** SrcSf ≤ 160 lines and SrcTypedSf ≤ 25. ≤ 6 builds at `ticket P2` on committed sources. **Every declaration runs at the default heartbeat limit.** A walk over it is CUT into its own declaration, as SrcSv's s2R0/s3R/s5R were, and never given a raised limit. (greenF's own 50M is stage 0b's and is not carried.) |

**What would show this file wrong:**
- a block that needs a region fact or a cell value to stay in range;
- a hypothesis on the claim;
- a new generic rule, or an edit to SrcR or SrcRS;
- any axiom beyond the three;
- a raised heartbeat limit;
- this file edited after SrcSf exists, except by a dated addendum.
