# RESULTS — STATUS-vir row 722, stage 2: cares_size_fixed's statics, env and value transfer (PREDICTIONS-CARES-SIZE-STATICS, pinned 3c8a571)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, with the red's tool (3c8a571, 13:53:34);
2. StaticsZv, EnvZv and TransferZv, copied in cmp-equal to their pre-pin scratch drafts, and the red, committed before any build
   (3d0affa, 13:53:43);
3. bf-417 (EnvZv and TransferZv together), then bf-418 (the red).

**All three files are GREEN at the first build** (bf-417: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsZv
1.1 s, EnvZv 1.2 s, TransferZv 1.4 s).
- `S2BE.zv_compile_noovf`: cares_size_fixed's S2B instance compiles by S1∘S2 against the scaled loader, every returning ⟶₂ run
  matched by a word run that ends `done` with a VRel-related `bits 64` result; open only `hsrc` (SrcInRange, stage 3). On the three
  axioms.
- `S2BS.zv_value_typed`: every returning ⟶₂ run of the typed instance returns `z + 2` as `bits 64` (strlen + 2), the region
  unchanged, from `ZV.cares_size_cv_value` through S1 and its converse. On the three axioms.

## Scored
| id | measured | verdict |
|---|---|---|
| ZS1 | `zv_ok2` by `rfl`, no hypothesis, on [propext]. | **HOLDS** |
| ZS2 | `zv_hT` (by `decide`), `zv_good`, `zv_hlen` and **`zv_link` by `rfl` with the one cap [cap name]**, each on [propext]. | **HOLDS** |
| ZS3 | `zv_value_typed` from `ZV.cares_size_cv_value`, NO new ⟶₂ lemma, on [propext, Classical.choice, Quot.sound]. The proof body is TransferAv's after the map (the comparator's 10 of 10 lines; the committed file is cmp-equal to the compared draft). | **HOLDS** |
| ZS4 | `zv_compile_noovf` on the three axioms, with `envRel_cap1 hb` from EnvAv, unchanged (EnvAv is not in the change set), `loader_ok`, `hsrc` open. | **HOLDS** |
| ZS5 | bf-418 (attempts/StaticsZvMutL.lean, line 36) gave `saltbuild EXIT=1` with **TWO errors, both on `zv_link`**: **:34:0** "Not a definitional equality" (the docstring line) and **:36:80** "Type mismatch". 0 errors elsewhere. | **HOLDS** |
| ZS6 | 44 / 31 / 56 lines (≤ 50 / 40 / 70). **2 builds** (bf-417 green, bf-418 the red; ≤ 3), `ticket P2` each, on committed sources; every module under 2 s. `git diff --name-only --diff-filter=MDR 3c8a571..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |

**6 of 6 HOLD.**

## Warnings (linter, recorded, not silenced)
- One: StaticsZv :29:21, "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice", in zv_good's `rcases hw with rfl <;> exact …`.
  It is the template's text: StaticsAv :47:21 carries the same warning (bf-291).

## Reading
- With no parameters, the static premises are closed facts (`ok2` by `rfl`, the table bound by `decide`), and the chain needs only
  the cap's binding (`zv_link`), which the red shows is load-bearing at the pinned sites.
- The files were drafted by hand, disclosed at the pin; the claim that their proof text is the template's was measured by a
  comparator before the pin, and its one difference (parentheses left by the dropped arguments) was named in the map, not hidden.

**Next:** stage 3 (SrcInRange) for cares_size_fixed: one loop (block 1 ↔ block 2), one load, one measure; pinned first.
