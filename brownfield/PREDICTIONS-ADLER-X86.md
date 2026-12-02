# PREDICTIONS — STATUS-vir row 588, stage 4: adler32_z through the x86 edge, by G

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`, BEFORE X86Av.lean exists in the tree and before any
build for it. Stages 0b–3 are green (RESULTS-ADLER-CV, -TYPED, -STATICS, -SRC). Row 583 step 1 (RESULTS-X86-GEN) built G,
`S3.B.G.compile_x86_noovf`, generic in Γ₀, the cap list and the word environment. Its `unesc_x86_of_gen` re-derived row 586's
x86 statement from G and ONE value rewrite. This stage is the first program whose x86 statement is written FROM G, with no
per-program composition.

## The object
- **`Brownfield/S2B/X86Av.lean`** (namespace `Brownfield.S2BX`), imports X86Gen (for G), EnvAv, SrcTypedAv, TransferAv, NoStick:
  - **`av_noFaultP`**: S3's NoFaultP for adler's typed instance, from `AV.adler_cv_safe` (stage 0b). The proof is row 586's
    uv_noFaultP text after names. The two hypotheses adler_cv_safe states over Int (`0 ≤ len ∧ len < 2⁶⁴`, `len ≤ L`) are cast
    from the Nat ones;
  - **`adler_x86`**: every terminating ⟶₂ run of the typed instance (len : Nat) is matched, at some x86 step count, by an x86
    state R3-related to a word run that ends `done`, with `VRel … avTr (valOf (bits 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b
    len))) ws`. Or it takes S3's resource exit. The proof is `intro`, ONE application of G with stages 1–3's premises, ONE `rw`
    by `av_value_typed`'s first conjunct, and `exact`.
- **`tools/mk_adler_x86_red.py`** (committed with this pin) writes the red, attempts/X86AvMutV.lean: X86Av with the value `rw`
  line deleted.

## Predictions
| id | prediction |
|---|---|
| AX1 | `av_noFaultP` is GREEN on the three axioms, with uv_noFaultP's proof text after names and the two casts. |
| AX2 | **`adler_x86` is PROVED** on the three axioms, with **no new S3, chain or composition lemma**: one application of G, one value rewrite. G's arguments are stage 1's `av_typedB`, `av_wfB` and `av_fnOk`; stage 2's `av_ok2`, `av_hlen`, `av_good`, `av_hT` and `envRel_cap1`; `loader_ok`; `av_noFaultP`; and stage 3's `av_srcInRange_typed`, with Lb ≤ 2⁶⁰ read from `Placed`. |
| AX3 | **Its hypotheses about the program are adler_cv_value's (hlen, hL, hb0), and the two S2 ranges (`inRange adler`, `inRange len`), and buf's region.** No cell value and no Args. The rest are G's x86-side premises, as unesc_x86_of_gen's. |
| AX4 | **Budget:** X86Av ≤ 110 lines. ≤ 2 builds to green at P2 on committed sources (≤ 3 counting the red). 0 edits to existing files: `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files. |
| AX5 | **The pinned red** (attempts/X86AvMutV.lean, audit mode, one line deleted): **ONE error, at adler_x86's final `exact ⟨mm, h⟩`**, because h then relates `valOf w`, not adler's value. av_noFaultP has 0 errors. So the value rewrite is load-bearing: G alone does not say WHAT is returned. |

## What would show this file wrong
- any lemma about adler's run, chain or x86 composition beyond the two above;
- a hypothesis about a cell value;
- an axiom beyond the three;
- a red whose site is not the one pinned;
- this file edited after X86Av.lean exists.
