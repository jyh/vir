# PREDICTIONS — STATUS-vir row 722, stage 2: cares_size_fixed's statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`, BEFORE any of the three files below exists in the tree
and before any build for them. Stages 0b (RESULTS-CARES-SIZE-CV, 6/6) and 1 (RESULTS-CARES-SIZE-TYPED, 8/8) are green. Row 588
stage 2 (PREDICTIONS-ADLER-STATICS, RESULTS-ADLER-STATICS: 6 of 6 HOLD; ONE cap, store-free, a `bits 64` value) is the template:
StaticsAv, EnvAv and TransferAv.

## The object (three files drafted BY HAND in scratch, and one red written by a tool)
The term has NO parameters, so most statement lines change (no binds, no range hypotheses, no `(adler len b : Int)`); a counted
generator would be literal blocks almost line for line. **The three files are drafted by hand**, and the claim they carry is that
**every proof body is the template's** after a name map: measured below by script, not asserted. Each file is copied into the tree
cmp-equal to its scratch draft, after this pin and before any build.
- **`Brownfield/S2B/StaticsZv.lean`** (`Brownfield.S2BS`, 44 lines): `zv_ok2 : Tm.ok2 eTyZ = true` by `rfl` (no hypothesis: every
  constant is T's own, so StaticsAv's body cut and its out-of-range control have no analogue); `zv_hT` (the closed table length
  `< 2^64`) by `decide`; `zv_good`, `zv_hlen`; and `zv_link : raiseT (lowerT (instL 0 [cap name] eTyZ)) = ZV.eZv' name` by `rfl`.
- **`Brownfield/S2B/EnvZv.lean`** (`Brownfield.S2BE`, 31 lines): `zv_compile_noovf`, EnvAv's `av_compile_noovf` without
  parameters: `envRel_cap1 hb` (name's cap), **imported from EnvAv, not copied** (a copy would clash in `S2BE`), `loader_ok`,
  `hsrc` open; the compiled run starts from `[scaleLay name, Ln]` and its result is VRel-related at `zvTr = bits 64`.
- **`Brownfield/S2B/TransferZv.lean`** (`Brownfield.S2BS`, 56 lines): `zv_lowerT_link`, `zv_frag_typed`, `zv_frag_eZv'` and
  `zv_value_typed`, whose statement is cares_size_cv_value's hypotheses (hz0, hzL, hzero, hnz, hz63) plus the frame, and whose
  post is `valOf w = valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))))` with the region unchanged.
- **`attempts/StaticsZvMutL.lean`** (ZS5, one line, by tools/mk_cares_size_statics_red.py): StaticsZv with zv_link's cap list
  `[cap name]` changed to `[cap (name + 1)]` (one cap, so a different value, as adler's AS5).

## Measured before this pin (no Lean)
- **Proof bodies, by script** (a scratch comparator: each template proof under a 14-name map and 7 argument-list rewrites for
  the dropped parameters, against the draft): av_good / zv_good 3 of 3 lines, av_compile_noovf / zv_compile_noovf 4 of 4,
  av_value_typed / zv_value_typed 10 of 10, **all EQUAL**. The first run DIFFERED on one line: the parentheses that held
  `eTyA adler len` are left around a bare `eTyZ`, which the draft writes without them; that is the map's last, named entry.
- 10 new declaration names (zv_ok2, zv_hT, zv_good, zv_hlen, zv_link, zv_compile_noovf, zv_lowerT_link, zv_frag_typed,
  zv_frag_eZv', zv_value_typed), each absent from Brownfield/ (`grep -r -F`); `NoZ` is SL's only (opened by name in TransferZv).
- **Sites in the red** (derived from the draft and the tool's one-line change; the mutant line is ASCII): `set_option
  maxRecDepth 200000 in` at :33, zv_link's DOCSTRING at :34, the changed line :36, its `rfl` at **:36:80**. By the measured rule
  (bf-273, bf-277, bf-287, bf-402, bf-414), the declaration-level error sits on the docstring's line, **:34:0**.

## Predictions
| id | prediction |
|---|---|
| ZS1 | `zv_ok2` is green by `rfl`, with no hypothesis, on [propext] at most. |
| ZS2 | `zv_hT` (by `decide`), `zv_good`, `zv_hlen` and `zv_link` are green. **`zv_link` holds by `rfl` with the one cap [cap name]**, which is `eZv'`'s substitution (stage 0b). |
| ZS3 | `zv_value_typed` is green on the three axioms, from `ZV.cares_size_cv_value`, with NO new ⟶₂ lemma and TransferAv's proof text after the map. |
| ZS4 | **EnvZv:** `zv_compile_noovf` is green on the three axioms, with `envRel_cap1` reused UNCHANGED from EnvAv, `loader_ok`, `hsrc` open. No premise specific to cares_size_fixed appears. |
| ZS5 | **The pinned red** (attempts/StaticsZvMutL.lean, audit mode): **TWO errors, both on `zv_link`**: "Not a definitional equality" at **:34:0** and the `rfl` term's mismatch at **:36:80**. 0 errors elsewhere. |
| ZS6 | **Budget:** StaticsZv ≤ 50 lines, EnvZv ≤ 40, TransferZv ≤ 70 (44, 31, 56). ≤ 3 builds at P2 on committed sources: ONE build of targets `Brownfield.S2B.EnvZv` and `Brownfield.S2B.TransferZv` together (bf-417), then the red (bf-418). Each module under 60 s. 0 edits to any existing file: `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. |

## What would show this file wrong
- a proof body that is not the template's after the map (the comparator, re-run on the committed files, must read 0 DIFFER);
- an axiom beyond the three; a red whose site is not the one pinned;
- an edit to EnvAv (envRel_cap1 must be reused as is);
- this file edited after the three files exist in the tree.
