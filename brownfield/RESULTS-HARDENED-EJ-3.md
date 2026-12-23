# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stages 1+2: the typed hardened instance and its values (pinned 4065eca)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (4065eca); the four objects,
committed before any build (81fdfe0); bf-527 (green); ADDENDUM 1 and the red; bf-528 (the red).

**The typing checker accepts c-ares 1.11.0's hardened writer, and both of its L2 values cross to the typed instance S2B compiles.**
`S2BS.wj_typedB` is the checker's decision on the hardened term (its 37 loads, 14 of them poison statements' faulting loads); the
controls fall as for the plain writer; `wj_value_typed` and `wj_value_typed_tight` are the plain theorems plus `hbyte`, by the same
S1 refinement and converse. The new text is renames, one docstring count and four `hbyte` lines.

| id | measured | verdict |
|---|---|---|
| HQ1 | The four committed files are byte-equal to the dry run (`cmp` 0 each). | **HOLDS** |
| HQ2 | bf-527: `wj_typedB`, `ctlWj_untyped`, `ctlWj_pair`, `ctlWj_nostore`, `ownWj_untracked`, `lift_tyWj` each green on [propext] (the controls are stated as `= false`, `= false`, `= false`, `= true`; a flip would be a red). | **HOLDS** |
| HQ3 | bf-527, the first build of the three: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; of the 19 axiom prints for the four files' declarations, 16 on [propext] and 3 (`wj_compile_noovf`, `wj_value_typed`, `wj_value_typed_tight`) on [propext, Classical.choice, Quot.sound]; each value statement, flattened with the names normalised, is the plain one with exactly the `hbyte` binder added. | **HOLDS** |
| HQ4 | bf-528 (audit, `hbyte` dropped from `wj_value_typed`'s application): `saltbuild EXIT=1`, **ONE error, at :49:96**, as ADDENDUM 1 placed it. | **HOLDS** |
| HQ5 | 2 logs (bf-527, bf-528) against the bound 4. `git diff --name-only --diff-filter=MDR 4065eca^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 6 new files: the control). | **HOLDS** |

**5 of 5 HOLD.**

## Where the 1.11.0 writer stands (row 738)
Stages 0–2 DONE in 8 logs (bf-521..528). Left: stage 3 (SrcEj from SrcEv, 466 lines, 33 `vrunRSN` → `vrunRSNJ`, namespace SRCW →
its own; SrcTypedEj) and stage 4a (X86Ej and X86TightEj: the 1.11.0 writer has a tight x86 value file the fixed writer does not).
PRICE-HARDENED-WRITERS ADDENDUM 1: the 1.11.0 writer 10–19 logs; 8 spent.
