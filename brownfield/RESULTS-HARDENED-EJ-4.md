# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stage 3: in-range evaluation of the HARDENED term (pinned cbfd3b6)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (cbfd3b6); the two objects,
committed before any build (482092c); bf-529 (green); ADDENDUM 1 and the red; bf-530 (the red).

**The hardened 1.11.0 writer evaluates in range under exactly the plain premise.** `SRCWJ.cares_p1_cvj_srcInRange` is the plain
claim renamed (name's region of length Ln ≤ 2⁶⁰, nothing about q0, no cell value, no `hbyte`); `vrunRSNJ` steps the 14 poison
statements in the 33 block lemmas with no hand step; `wj_srcInRange_typed` carries it to the typed instance as before.

| id | measured | verdict |
|---|---|---|
| HZ1 | The two committed files byte-equal to the dry run (`cmp` 0 each). | **HOLDS** |
| HZ2 | bf-529, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 12 axiom prints for the two files' declarations, each [propext, Classical.choice, Quot.sound]. With the names mapped back, `cares_p1_cvj_srcInRange`'s statement is byte-equal to the plain one (`cmp` 0, 2 lines), and `wj_srcInRange_typed`'s statement lines are equal (its `diff` is in the proof term's renamed names only). | **HOLDS** |
| HZ3 | bf-530 (audit, `hLn` weakened to `Ln ≤ 2 ^ 63` in the claim only): `saltbuild EXIT=1`, **ONE error, at :454:34**, as ADDENDUM 1 placed it. | **HOLDS** |
| HZ4 | 2 logs (bf-529, bf-530) against the bound 3. `git diff --name-only --diff-filter=MDR cbfd3b6^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 4 new files: the control). | **HOLDS** |

**4 of 4 HOLD.**

## Where the 1.11.0 writer stands (row 738)
Stages 0–3 DONE in 10 logs (bf-521..530). Left: stage 4a, X86Ej and X86TightEj (the 1.11.0 writer's x86 value and tight value:
the fixed writer had only the first), the claims gaining `hbyte`. PRICE-HARDENED-WRITERS ADDENDUM 1: the 1.11.0 writer 10–19 logs;
10 spent.
