# PREDICTIONS — STATUS-vir row 722 cares_count stage 2: statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`, BEFORE any of the files below exists in the tree and
before any build for them. Stages 0b (6/6) and 1 (8/8) for cares_count are green. The template is this row's cares_size_fixed
stage 2 (PREDICTIONS-CARES-SIZE-STATICS, 6/6): StaticsZv, EnvZv, TransferZv, which have the same shape (NO parameters, ONE cap).

## The object (three files and one red, written by tools/mk_cares_count_s2.py)
Each file's header comment is replaced whole; then ordered COUNTED replacements (whole-word names: Γz→Γk, eTyZ→eTyK, zvTr→kvTr,
every `zv_` lemma to `kv_`, `ZV.eZv'`→`KV.eKv'`, the ids ZS→KS; the qualified `#print` names by their own rows), with a residue
check (nothing of cares_size_fixed's survives). The value is the one non-name change, by three literal rows in TransferKv:
`hz63 : z < 2 ^ 63` → **`hK : cntK name fn z < 2 ^ 31`** (cares_count_cv_value's hypothesis), the post's value → **`valOf (.const
(.bits .w32 (BitVec.ofNat 32 (cntK name fn z))))`** (PostK's `bv32`), the call → `KV.cares_count_cv_value … hK`, plus `open
Brownfield.CK (cntK)`.
- **StaticsKv** (44 lines): `kv_ok2` by `rfl`, `kv_hT` by `decide`, `kv_good`, `kv_hlen`, `kv_link` by `rfl`.
- **EnvKv** (31 lines): `kv_compile_noovf` with EnvAv's `envRel_cap1` imported, `loader_ok`, `hsrc` open; result at `bits 32`.
- **TransferKv** (57 lines): `kv_lowerT_link`, `kv_frag_typed`, `kv_frag_eKv'`, `kv_value_typed`.
- **attempts/StaticsKvMutL.lean**: StaticsKv with kv_link's cap list at `[cap (name + 1)]`.

## Measured before this pin (no Lean)
- `--derive` over the three sources: first run 2 counts wrong (EnvZv's `eTyZ` 6, not 7; `zv_compile_noovf` 2, not 1: the
  docstring's bold name) and 3 residues (two docstring `` `eZv'` `` mentions with no row, and my own header naming the template
  "cares_size_fixed"). Each was fixed in the tool from the measurement; the re-run reads 0 mismatches and no residue.
- The dry run: StaticsKv 44, EnvKv 31, TransferKv 57 lines; 10 new names, each absent from Brownfield/.
- The red's sites (the tool prints them from the mutant): `set_option` :33, kv_link's DOCSTRING :34, the changed line :36, its
  `rfl` at **:36:80**.

## Predictions
| id | prediction |
|---|---|
| KS1 | `kv_ok2` by `rfl`, no hypothesis, on [propext] at most. |
| KS2 | `kv_hT`, `kv_good`, `kv_hlen` and **`kv_link` by `rfl` with the one cap [cap name]** are green. |
| KS3 | `kv_value_typed` is green on the three axioms from `KV.cares_count_cv_value`, NO new ⟶₂ lemma, TransferZv's proof text after the names and the one call row. |
| KS4 | `kv_compile_noovf` is green on the three axioms with `envRel_cap1` from EnvAv unchanged. |
| KS5 | **The red** (audit mode): **TWO errors, both on `kv_link`**, at **:34:0** and **:36:80**; 0 elsewhere. |
| KS6 | ≤ 3 builds at P2 on committed sources: bf-427 (`Brownfield.S2B.EnvKv` and `Brownfield.S2B.TransferKv` together), then bf-428 (the red). Each module under 60 s. `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. |

## What would show this file wrong
- an axiom beyond the three; a red whose site is not the one pinned; an edit to EnvAv or any Zv file;
- a hand edit to a generated file; this file edited after the files exist in the tree.
