# PREDICTIONS — STATUS-vir row 722 cares_encode stage 2: statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE any of the files below exists in the tree and
before any build for them. Stages 0a (5/5), 0b (6/6) and 1 (8/8) are green. The template is the 1.12.0 writer's stage 2
(PREDICTIONS-CARES-ENCODE-FIXED-STATICS, 6/6): StaticsFv, EnvFv, TransferFv (the same two caps, name first; the same shape).

## The object (three files and one red, written by tools/mk_cares_encode_s2.py)
Each file's header replaced whole; then 52 ordered COUNTED replacements (names: Γe→Γw, eTyE→eTyW, fvTr→wvTr, every `fv_` lemma
to `wv_`, `FV.eFv'`→`EV.eEv'`, the ids FS→WS). The value: both of TransferFv's lemmas keep their shape and proof text; their
hypothesis `hz64` becomes **`hlab : labsLt (2 ^ 31) (bsR name fn z 0)`** (the 1.11.0 values' own: each label shorter than 2^31,
len being an i32), the calls go to `EV.cares_p1_cv_value` (room z + 2) and `EV.cares_p1_cv_value_tight` (the tight room), and
TransferEv opens `Brownfield.CP (labsLt)`. The red: StaticsEvMutL, `wv_link`'s two caps SWAPPED.
- Measured before this pin: `--derive` 52 rows. The first run had 5 mismatches, all my typed counts (the link/frag names occur 3
  times, not 4; the `fv_value_typed` print row was a prefix of the `_tight` one) and one false residue (`2 ^ 64` is StaticsFv's
  table bound, legitimately carried); fixed in the tool, then 0 mismatches and no residue.
- The dry run: StaticsEv 44, EnvEv 32, TransferEv 85 lines; the red's `rfl` at **:36:95** (line :36 changed). The census on the
  three outputs: 0 findings (TransferEv's 7 named opens include `labsLt`).

## Predictions
| id | prediction |
|---|---|
| WS1 | `wv_ok2` by `rfl`, on [propext] at most. |
| WS2 | `wv_hT`, `wv_good`, `wv_hlen` and **`wv_link` by `rfl` with [cap name, cap q0]** are green. |
| WS3 | **`wv_value_typed` AND `wv_value_typed_tight`** are green on the three axioms from `EV.cares_p1_cv_value` and `EV.cares_p1_cv_value_tight`, NO new ⟶₂ lemma, TransferFv's proof text after the names, the hypothesis and the call rows. |
| WS4 | `wv_compile_noovf` is green on the three axioms with `envRel_cap2` from EnvCv unchanged. |
| WS5 | **The red** (audit mode): **TWO errors, both on `wv_link`**, at **:34:0** and **:36:95**; 0 elsewhere. |
| WS6 | ≤ 3 builds at P2 on committed sources: bf-448 (`Brownfield.S2B.EnvEv` and `Brownfield.S2B.TransferEv` together), then bf-449 (the red). Each module under 60 s. `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |

## What would show this file wrong
- an axiom beyond the three; a red whose site is not the one pinned; an edit to EnvCv or any Fv file;
- a hand edit to a generated file; this file edited after the files exist in the tree, except a dated addendum.
