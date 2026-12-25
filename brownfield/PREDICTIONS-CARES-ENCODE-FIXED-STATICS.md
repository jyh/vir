# PREDICTIONS — STATUS-vir row 722 cares_encode_fixed stage 2: statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE any of the files below exists in the tree and
before any build for them. The writer's stages 0a (4/4), 0b (5 of 6 as pinned, FV3 holding as amended) and 1 (8/8) are green. The
template is this row's cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS, 6/6): StaticsKv, EnvKv, TransferKv (NO parameters,
a `bits 32` result). What is new here is the SECOND cap, whose shapes are row 705's (StaticsUp, EnvUp, TransferUp).

## The design choice (bank 170 item 1): BOTH values, and item 5 composes the general one
The writer has two L2 values over `eFv'`, with ONE post (`PostV name q0 Ln Lq fn (bv32 (retC (enc s))) (put q0 (enc s).1 fq)`):
`FV.cares_fixed_cv_value` (room `z + 2 ≤ Lq`) and `FV.cares_fixed_cv_value_tight` (room `|(enc s).1| ≤ Lq`). Both are transferred,
in one file, by one proof text. **Item 5 composes `fv_value_typed` (z + 2):** row 709's L2 `cares_versions` calls
`cares_fixed_value … (z + 2).toNat …`, the size function's return (GreenCaresVersions.lean:37), and PRICE-CARES-ITEM5-X86 asks for
the writer's return in a region of the size function's length. The tight one is carried for a room the size function does not
give (p1's writer is tight-only, `cares_p1_value_tight`); it costs one copied lemma.

## The object (three files and one red, written by tools/mk_cares_encode_fixed_s2.py)
Each file's header comment is replaced whole; then ordered COUNTED replacements (whole-word names: Γk→Γe, eTyK→eTyE, kvTr→fvTr,
every `kv_` lemma to `fv_`, `KV.eKv' name`→`FV.eFv' q0 name`, the ids KS→FS; the `#print` names by their own rows), with a
residue check (nothing of cares_count's survives: no `cntK`, `envRel_cap1`, `EnvAv`, `[true]`, `hK`, `VULNERABLE`). The second
cap: every `[.const (.cap name)]` becomes `[.const (.cap name), .const (.cap q0)]` (name FIRST: `eFv' q0 name` substitutes name
first, as `eUp' ua size fr k` substitutes fr first for row 705's `[fr, ua]`), every `(name : Int)` binder gains q0, and EnvFv takes
q0's lookup, q0's two loader words and EnvCv's `envRel_cap2`. The value: TransferKv's post becomes PostV's two regions, its call
`FV.cares_fixed_cv_value … hz64 hroom`; then `fv_value_typed_tight` is a COPY of the generated `fv_value_typed` block under three
counted rows (docstring, `hroom`→`hOutL`, the call to `_tight`).
- **StaticsFv** (44 lines): `fv_ok2` by `rfl`, `fv_hT` by `decide`, `fv_good` (p1's `rcases hw with rfl | rfl`), `fv_hlen`, `fv_link` by `rfl`.
- **EnvFv** (33 lines): `fv_compile_noovf` with EnvCv's `envRel_cap2` imported, `loader_ok`, `hsrc` open; result at `bits 32`.
- **TransferFv** (85 lines): `fv_lowerT_link`, `fv_frag_typed`, `fv_frag_eFv'`, `fv_value_typed`, `fv_value_typed_tight`.
- **attempts/StaticsFvMutL.lean**: StaticsFv with fv_link's two caps SWAPPED (`[cap q0, cap name]`): the order is this stage's new claim.

## Measured before this pin (no Lean)
- `--derive` over the three sources: 71 rows (counted by `grep -cF ' measured '`; a draft of this line typed 72, the output's
  line count), **0 mismatches, no residue**, at both runs: before and after one layout-only edit of the tool (two long lines
  wrapped as EnvUp/TransferUp wrap them, and one blank line).
- The dry run: StaticsFv 44, EnvFv 33, TransferFv 85 lines; 11 new names (`fv_ok2 fv_hT fv_good fv_hlen fv_link fv_compile_noovf
  fv_lowerT_link fv_frag_typed fv_frag_eFv' fv_value_typed fv_value_typed_tight`), each in 0 files under Brownfield/ (`git grep
  -F -c`; the control `kv_good` in 3).
- **The opened-name collision census, BEFORE the pin** (bank 170's 0b miss, FV3): a NEW tool, **tools/open_census.py**, committed
  with this pin. It reads every `open P (…)` of a file and reports a name that a whole-opened namespace or an enclosing one also
  declares, within the file's transitive import closure. **Control:** on 7567c7a's GreenCaresFixedCvV2 (bf-433's red file) it
  reports `COLLIDES encW … vs VIRC.encW (compiler/VIRC/Word.lean:100)`, rc 1; on the committed (qualified) file, 0 findings, rc 0.
  Its first cut counted declarations tree-wide and reported `PostV` shadowed by `Brownfield.PostV` (GreenAdlerV1:19), a module V2
  does not import; the import closure was added before this pin, and the control re-run reads as above. **On the three dry-run
  outputs (`--dry`): 0 findings, rc 0** (TransferFv's 6 named opens `NoZ bsR put bv32 enc retC`: 0 collide, 0 shadowed). The
  stage-1 names the outputs use (`Γe eTyE fvTr fvArg fvTa`) and `envRel_cap2`, `loader_ok`: each declared once in the tree.
- The red's sites (the tool prints them from the mutant): `set_option` :33, fv_link's DOCSTRING :34, the changed line :36, its
  `rfl` at **:36:95**.

## Predictions
| id | prediction |
|---|---|
| FS1 | `fv_ok2` by `rfl`, no hypothesis, on [propext] at most. |
| FS2 | `fv_hT`, `fv_good`, `fv_hlen` and **`fv_link` by `rfl` with the two caps [cap name, cap q0], name first** are green. |
| FS3 | **`fv_value_typed` AND `fv_value_typed_tight`** are green on the three axioms from `FV.cares_fixed_cv_value` and `FV.cares_fixed_cv_value_tight`, NO new ⟶₂ lemma, TransferKv's proof text (the same as row 705's TransferUp) after the names and the call rows. |
| FS4 | `fv_compile_noovf` is green on the three axioms with `envRel_cap2` from EnvCv unchanged. |
| FS5 | **The red** (audit mode): **TWO errors, both on `fv_link`**, at **:34:0** and **:36:95**; 0 elsewhere. |
| FS6 | ≤ 3 builds at P2 on committed sources: bf-438 (`Brownfield.S2B.EnvFv` and `Brownfield.S2B.TransferFv` together), then bf-439 (the red). Each module under 60 s. `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. |

## What would show this file wrong
- an axiom beyond the three; a red whose site is not the one pinned (a swap that `rfl` accepts would mean the order is not checked);
- an `Ambiguous` or unknown-identifier error from a name the census passed (the census's reach, not the build's);
- an edit to EnvCv, EnvKv, any Kv or Fv file of stages 0a–1; a hand edit to a generated file; this file edited after the files
  exist in the tree.
