# RESULTS — STATUS-vir row 743, sum_copy's stages 1+2 (pinned 2919bf9)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (2919bf9); the four objects,
committed before any build; bf-546 (green); ADDENDUM 1 and the red; bf-547 (the red).

**The typing checker accepts hardened sum_copy (its 17 stores and 2 poison statements), and its value crosses to the typed
instance with no new premise.** `S2BS.sfj_value_typed`'s statement is the plain `sf_value_typed`'s, token for token, but for its own
name and the typed term's (`eTyF` → `eTySfj`).

| id | measured | verdict |
|---|---|---|
| SQ1 | The four committed files `cmp` 0 against the dry run. | **HOLDS** |
| SQ2 | bf-546: `sfj_typedB`, `ctlSfj_untyped`, `ctlSfj_tint`, `ctlSfj_nostore` (stated `= false`), `ownSfj_untracked` (`= true`), `lift_tySfj` green on [propext]. | **HOLDS** |
| SQ3 | bf-546, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 19 axiom prints, 17 on [propext], 2 on the three; a token diff of `sfj_value_typed` against `sf_value_typed`: 214 tokens each, two replacements (the theorem's name, the typed term's), nothing else. | **HOLDS** |
| SQ4 | bf-547 (audit, `hf` dropped): `saltbuild EXIT=1`, **ONE error, at :40:58** (application type mismatch), as placed. | **HOLDS** |
| SQ5 | 2 logs (bf-546, bf-547) against the bound 3. `git diff --name-only --diff-filter=MDR 2919bf9^..HEAD -- '*.lean' tools/` lists 0 (`A`: the 6 new files, the control). | **HOLDS** |

**5 of 5 HOLD.** Row 743: stages 0–2 DONE in 5 logs (bf-543..547). Left: stage 3 (SrcSf, 203 lines, hand-stepped block lemmas:
block 0 now opens with T's 16 poison-fill stores and block 4 carries the 2 statements, so read y0R and y4R before pricing it as a
rename) and stage 4a (X86Sf by renames). PRICE-HARDENED-NEXT's 5–9 logs: 5 spent; stage 3's block-0 change was not in that price.
