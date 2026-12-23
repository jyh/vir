# PREDICTIONS — STATUS-vir row 596, stage 4: sum_copy through the x86 edge, by G (adler's row 588 stage 4)

Pinned 2026-12-02 by the 134th vir head on local branch `brownfield-layer`, BEFORE X86Sf.lean exists in the tree and before any
build for it.

**State of the earlier stages at this pin:**
- stage 0b is green (RESULTS-SUMCOPY-CV);
- stage 1 is green (RESULTS-SUMCOPY-TYPED);
- stages 2 and 3 are pinned and committed but NOT yet built: bf-312 and bf-314 have waited over an hour on the fleet lock.
- So a red in stage 2 or 3 reds this stage at its import. This pin says so in advance, and X86Sf's build fires only after bf-314
  reads green.

## The object
**`Brownfield/S2B/X86Sf.lean`** (namespace `Brownfield.S2BX`) imports X86Gen, EnvSf, SrcTypedSf, TransferSf, NoStick and StmtId.
- **`sf_noFaultP`:** S3's NoFaultP for sum_copy's typed instance. It comes from `SF.greenF`'s safety half (stage 0b) through the
  common IR program (`sf_lowerT_link`). Its proof is av_noFaultP's text with sum_copy's names.
- **`sumcopy_x86`:** every terminating ⟶₂ run of the typed instance `instL 0 [cap pb, cap p] (eTyF n)` is matched, at some x86
  step count, by an x86 state R3-related to a word run that ends `done` with
  `VRel … sfTr (valOf (b32 (sumTo f p (min n 16)))) ws`. Otherwise it takes S3's resource exit.
  - The driver call passes `[scaleLay pb, 16, scaleLay p, L]`: **the frame is a CALLER region** (DESIGN-ALLOC's first limit),
    and the docstring says so.
  - The proof is `intro`, ONE application of G, ONE `rw` by `sf_value_typed`'s first conjunct, and `exact`.
- Then `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.sumcopy_x86`, in the same file.

**tools/mk_sumcopy_x86_red.py** is committed with the file. It writes the red, attempts/X86SfMutV.lean: X86Sf with the value `rw`
line deleted.

## Predictions
| id | prediction |
|---|---|
| SX1 | `sf_noFaultP` is GREEN on the three axioms, with av_noFaultP's proof text after names. greenF's hypotheses need no casts: they are Int already. |
| SX2 | **`sumcopy_x86` is PROVED** on the three axioms, with **no new S3, chain or composition lemma**: one application of G and one value rewrite. G's arguments are:<br>– stage 1's `sf_typedB`, `sf_wfB`, `sf_fnOk`;<br>– stage 2's `sf_ok2`, `sf_hlen`, `sf_good`, `sf_hT`, and `envRel_cap2 hbR hsR` (the frame first);<br>– `loader_ok`;<br>– `sf_noFaultP`;<br>– stage 3's `sf_srcInRange_typed`, which takes no hypothesis. |
| SX3 | **Its hypotheses about the program are greenF's four (hn1, hn2, hL, hf), plus the two region lookups (src's L, the frame's 16) and the precondition.** `inRange n` is DERIVED from hn1/hn2 (`inRange_of`), never assumed. There is no `Placed` bound for stage 3 (SC1), and no hypothesis about the frame's contents g. The rest are G's x86-side premises, as in adler_x86. |
| SX4 | **`#stmt_id` passes**: sumcopy_x86's statement IS G's at its own arguments, up to the one VRel value rewrite. |
| SX5 | **Budget:** X86Sf ≤ 100 lines. ≤ 2 builds to green at P2 on committed sources (≤ 3 counting the red). 0 edits to existing files. |
| SX6 | **The pinned red** (attempts/X86SfMutV.lean, audit mode, one line deleted) gives **ONE error, at sumcopy_x86's final `exact ⟨mm, h⟩`**: h then relates `valOf w`, not sum_copy's value. sf_noFaultP has 0 errors. |

## What would show this file wrong
- any lemma about sum_copy's run, chain or x86 composition beyond the two above;
- a hypothesis about the frame's contents;
- an assumed `inRange n`;
- an axiom beyond the three;
- a red whose site is not the one pinned;
- this file edited after X86Sf.lean exists.
