# RESULTS — STATUS-vir row 735 stages 1 + 2: the HARDENED count typed, its statics, its value on the typed instance (pinned e7befb4)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (e7befb4); the four
files derived, committed before any build (dc96030); bf-496 (green); ADDENDUM 1 and the red (decc7ba); bf-497 (the red).

**Stages 1 and 2 carried the hardened count unchanged in proof text.** The hardened (`--poison-join`) cares_count term is typed for
S2-B (`kj_typedB`, by the checker's decision, TRUE: the five poison statements type in this program), meets S2-B's static premises,
and its L2 value transfers to the TYPED instance S2-B compiles (`kj_value_typed`), each at its FIRST build, from row 722's files
under renames. The one change of content is the byte premise, threaded from stage 0b into `kj_value_typed`.

| id | measured | verdict |
|---|---|---|
| HJ1 | The four committed files are byte-equal to the pinned dry run (`cmp` 0 each); the tool's map-back check: TypedKj 4 lines (provenance, KT3's docstring), StaticsKj 1, EnvKj 1, TransferKj 6 (provenance, docstring, the `hbyte` binder, the application). | **HOLDS** |
| HJ2 | bf-496: TypedKj GREEN; `kj_typedB`, `lift_tyKj`, `ctlKj_untyped` (= false), `ctlKj_pair` (= false), `ctlKj_nostore` (= true), `ownKj_untracked` (= true), `kj_wfB`, `kj_fnOk`, each on [propext]. | **HOLDS** |
| HJ3 | bf-496 is the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 18 axiom sets for the four files, 16 on [propext], 2 (`kj_compile_noovf`, `kj_value_typed`) on the three; `kj_value_typed` = `kv_value_typed`'s hypotheses plus `hbyte` (HJ1's map-back). | **HOLDS** |
| HJ4 | bf-497 (audit, `hbyte` dropped from the application): `saltbuild EXIT=1`, **ONE error, at :46:82** (`Application type mismatch`), as ADDENDUM 1 placed it. | **HOLDS** |
| HJ5 | 2 logs (bf-496, bf-497) against the bound 4. `git diff --name-only --diff-filter=MDR e7befb4^..HEAD -- '*.lean' tools/` lists 0 (and 0 over every path). | **HOLDS** |

**5 of 5 HOLD.**

## A slip before the addendum was committed
ADDENDUM 1's first draft typed the axiom split as "15 and 3"; a `grep` over the log gave 16 and 2, and the draft was corrected before
the commit (the committed addendum carries the counted figures).

## What it says, and what it does not
- Row 735 so far: stages 0a–2 in 5 logs (bf-493..497) and 1 diagnostic, against the price's step 2 band of 10–16 for the whole count
  chain. Stage 3 (in range, SrcKj/SrcTypedKj with `vrunRSNJ`) and stage 4 (x86) remain.
- The checker's TRUE is measured on this term only; one program, five statements.
