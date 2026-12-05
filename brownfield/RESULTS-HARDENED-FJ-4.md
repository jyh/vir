# RESULTS — STATUS-vir row 738, the fixed writer's stages 1 + 2 (pinned 4f9d1dd)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (4f9d1dd); the four files, committed
before any build (e27b3ca); bf-515 (green); ADDENDUM 1 and the red (42b67b3); bf-516 (the red).

**Stages 1 and 2 carried the hardened writer unchanged in proof text.** The hardened (`--poison-join --movechk-formed`) c-ares
1.12.0 writer is typed for S2-B (`fj_typedB`, the checker's TRUE: its 14 poison statements type beside its six stores), meets S2-B's
static premises, and both of its L2 value claims transfer to the typed instance (`fj_value_typed`, `fj_value_typed_tight`), each at
its FIRST build, from row 722's files under renames. The one change of content is `hbyte`, threaded from stage 0.

| id | measured | verdict |
|---|---|---|
| HU1 | The four committed files byte-equal to the pinned dry run (`cmp` 0 each). | **HOLDS** |
| HU2 | bf-515: TypedFj GREEN; `fj_typedB`, `lift_tyFj`, `ctlFj_untyped` (= false), `ctlFj_pair` (= false), `ctlFj_nostore` (= false), `ownFj_untracked` (= true), `fj_wfB`, `fj_fnOk`, each on [propext]. | **HOLDS** |
| HU3 | bf-515 is the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 19 axiom sets, 16 on [propext], 3 (`fj_compile_noovf`, `fj_value_typed`, `fj_value_typed_tight`) on the three; the two value theorems = the plain hypotheses + `hbyte` (the tool's map-back). | **HOLDS** |
| HU4 | bf-516 (audit, `hbyte` dropped from `fj_value_typed`'s application): `saltbuild EXIT=1`, **ONE error, at :49:99**, as ADDENDUM 1 placed it. | **HOLDS** |
| HU5 | 2 logs (bf-515, bf-516) against the bound 4. `git diff --name-only --diff-filter=MDR 4f9d1dd^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**5 of 5 HOLD.**

## Where the fixed writer stands (row 738)
Stages 0a–2 DONE in 10 logs (bf-507..516), 23 of 23 predictions, every object green at its first build. Left: stage 3 (SrcFj and
SrcTypedFj from SrcFv/SrcTypedFv, 466 lines, 33 `vrunRSN` → `vrunRSNJ`; tools/mk_cares_count_cvj_s3.py is the template) and stage
4a (X86Fj from X86Fv; tools/mk_cares_count_cvj_s4.py), then the 1.11.0 writer. 10 of 23–41 logs spent.
