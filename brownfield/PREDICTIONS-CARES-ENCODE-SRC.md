# PREDICTIONS — STATUS-vir row 722 cares_encode stage 3: the 1.11.0 writer's SrcInRange

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE SrcEv or SrcTypedEv exists in the tree and
before any build for them. Stages 0a–2 are green (RESULTS-CARES-ENCODE-CV0, -CV, -TYPED, -STATICS). The template is the 1.12.0
writer's stage 3 (SrcFv, RESULTS-CARES-ENCODE-FIXED-SRC: 6 of 7, every block green at the first build).

## The object (tools/mk_cares_encode_src.py, from SrcFv and SrcTypedFv; never retyped)
The two terms differ in len's WIDTH only (RESULTS-CARES-ENCODE-CV0 EC5: 15 token spans, blocks 0/7's len constants and the ops of
blocks 14, 16, 18). So SrcEv is SrcFv under counted replacements (26 rows, derive 0 mismatches after three typed counts were
corrected from the measurement): namespace SRCW (free in the tree); CP's state `sC` with `ln : BitVec 32` (41 `BitVec 64` → 32);
the EV names (FatEv, FatEv_subst ×33, ev_chain, ev_default, eEv'); `hinr`'s lists `[CP.sC, CS.bv32]`; block 16's docstring
(`cmp slt 32`); and **block 14's lemma f14R REPLACED whole** by cares_count's k5R shape (`vnorm`, then SrcRW's `srcR_mopW` at
every word: block 14's `len++` is a CHECKED `chk addNsw .w32` here, an unchecked `bin add 64` in 1.12.0). SrcTypedEv is
SrcTypedFv with the names changed. Dry run: SrcEv 466 lines, SrcTypedEv 21; the census on both: 0 findings.

## The claim
`cares_p1_cv_srcInRange (q0 name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
SrcInRange (eEv' q0 name, σ)`: the 1.12.0 writer's hypotheses exactly, q0 free.

## Predictions
| id | prediction |
|---|---|
| WR1 | **The claim is GREEN with exactly `hf` and `hLn`:** no q0 region, no cell value, NoZ, zero byte, room, and NO label bound (the value's `hlab` is not needed: a label whose length overflows the i32 is a run stuck at block 14). |
| WR2 | **f14R closes by `srcR_mopW`** (the only lemma whose proof text differs from SrcFv's); every other block lemma closes with SrcFv's text under the name map, including block 16's `cmp slt 32` and block 18's `trunc 8 32`. |
| WR3 | The three loops and their invariants are SrcFv's: f8R (Ln − p), f19R (Ln − p) under m ≤ p and t ≤ p + 1, f4R (Ln − m) under 0 ≤ t ≤ m ≤ Ln. |
| WR4 | `wv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. |
| WR5 | **Budget:** ≤ 3 builds at P2 on committed sources (target `Brownfield.S2B.SrcTypedEv`); SrcEv 466 lines and SrcTypedEv 21 (the dry run's, derived); no heartbeat option; a red's site is read before any fix. |
| WR6 | 0 edits to existing files (`git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0); every printed lemma on the three axioms. |

Build: `./logged-build.sh bf-450 Brownfield.S2B.SrcTypedEv` on committed sources (P2, O111).

## What would show this file wrong
- f14R needing anything beyond `srcR_mopW` (a fact about the add's success; a bound on len);
- a block lemma of SrcFv's text failing on the 32-bit state; a measure failing at a hand-off;
- an axiom beyond the three; a raised limit; this file edited after SrcEv is committed, except a dated addendum.
