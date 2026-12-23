# RESULTS — STATUS-vir row 745, D6's stages 1 + 2: typed, statics, env, and the value on the typed instance (HARDENED; pinned ae2b453)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (ae2b453); the
objects, committed before any build (5f4f55b); bf-582 (green); ADDENDUM 1, the red and bf-582's log (fa67bcd); bf-583 (the red).

**TypedS's store-capable checker types the HARDENED D6 term unchanged, and the value crosses to S2-B's typed instance with ONE
premise more than the plain one.** `S2BS.uj_value_typed` is `uv_value_typed` plus `hbyte`. Every file is a rename of its plain
source: the tool's map-back finds only the provenance lines and TransferUj's two `hbyte` lines.

| id | measured | verdict |
|---|---|---|
| HU9 | TypedUj, StaticsUj, EnvUj, TransferUj byte-equal to the dry run (`cmp` 0 each, before 5f4f55b). | **HOLDS** |
| HU10 | bf-582: TypedUj GREEN; `uj_typedB`, `lift_tyUj`, `ctlUj_untyped` (= false), `ctlUj_bits` (= false), `ctlUj_nostore` (= false), `ownUj_untracked` (= true), `uj_wfB`, `uj_fnOk`, each on [propext]. | **HOLDS** |
| HU11 | bf-582 is the first build (targets the four modules): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 19 axiom sets, 17 on [propext], 2 (`uj_compile_noovf`, `uj_value_typed`) on the three; `uj_value_typed` = the plain hypotheses + `hbyte` (the tool's map-back). | **HOLDS** |
| HU12 | bf-583 (audit, `hbyte` dropped from the application): `saltbuild EXIT=1`, **ONE error, at :45:93**, as ADDENDUM 1 placed it. | **HOLDS** |
| HU13 | 2 logs (bf-582, bf-583) against the bound 4. `git diff --name-only --diff-filter=MDR ae2b453^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**5 of 5 HOLD.**

## What it says, and what it does not
- `uj_compile_noovf` (EnvUj) keeps `SrcInRange` as a hypothesis, as the plain one does; stage 3 (SrcUj over the hardened term with
  `vrunRSNJ`) and stage 4a (InstUj, X86Uj) are not done. 4 logs so far against D6's 5–11.
