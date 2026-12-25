# RESULTS — STATUS-vir row 734 stages 1 + 2: the HARDENED term typed, its statics and its value on the typed instance (pinned 692177f)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (692177f); the four files derived by asserted
renames and the one hand edit, committed before any build; bf-477; ADDENDUM 1 and the red; bf-478.

**Stages 1 and 2 carried the hardened term unchanged in proof text.** The hardened (`--poison-join`) cares_size_fixed term is
typed for S2-B (`zj_typedB`, by the checker's decision), meets S2-B's static premises, and its L2 value transfers to the TYPED
instance S2-B compiles (`zj_value_typed`), each at its FIRST build, from row 722's files under renames. The one change of content
is the byte premise, threaded from stage 0b into `zj_value_typed`.

| id | measured | verdict |
|---|---|---|
| HY1 | Every rename fired as counted (mk_zj1's printed counts); `diff` against the sources with names normalised back: each file differs by ONE provenance line, and TransferZj also by the `hbyte` premise and its use. | **HOLDS, with the provenance line, which the wording did not list** |
| HY2 | bf-477: TypedZj GREEN: `zj_typedB` and the controls `ctlZj_untyped` (false), `ctlZj_pair` (false), `ctlZj_nostore` (true), `ownZj_untracked` (true), as in row 722. | **HOLDS** |
| HY3 | bf-477: `saltbuild EXIT=0` at the first build, 0 errors in both orders, 0 `sorry`; 25 printed axiom sets, all within the three (21 on [propext], 4 on all three); `zj_value_typed` = `zv_value_typed`'s hypotheses + `hbyte`. | **HOLDS** |
| HY4 | bf-478 (audit, `hbyte` dropped from the application): `saltbuild EXIT=1`, **ONE error at :45:83**, as pinned. | **HOLDS** |
| HY5 | 2 logs (bf-477, 478) against the bound 4. `git diff --name-only --diff-filter=MDR 692177f^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**5 of 5 HOLD.**

## Where the chain stands for the hardened term
Stages 0a, 0b, 1, 2 DONE in 6 logs (bf-473..478; two of them the pinned reds). Left: stage 3 (`SrcZv`'s in-range proof steps
the blocks like the value proof and will meet the poison statement: one `letIteT_rule`-shaped step for `SrcInRange`, or the byte
premise there too) and stage 4 (X86 application, witness, main side). PRICE-HARDENED-CHAIN's band is 9–16 for the whole chain;
6 are used.
