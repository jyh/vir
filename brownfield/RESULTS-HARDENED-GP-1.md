# RESULTS — STATUS-vir row 740: the 1.11.0 writer in the z + 2 room, grounded, hardened and plain (pinned d809ff3)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (d809ff3); the objects, committed
before any build (1bd178f); bf-540 (green); ADDENDUM 1; bf-541 and bf-542 (the reds); the census at c1dc547.

**Every hardened x86 headline is now grounded, and the plain list has one ungrounded headline fewer.** `cares_p1_x86j_value` (the
hardened 1.11.0 writer in the z + 2 room) and its plain twin `cares_p1_x86_value` are each applied at "a" with every argument
closed, at the writer's own finishing run, and each has its main side: the x86 run reaches `done` with words VRel-related to
retC (enc s), no resource disjunct.

| id | measured | verdict |
|---|---|---|
| HP1 | X86WitEjP and X86WitEvP `cmp` 0 against the pinned dry run's scratch copies. | **HOLDS** |
| HP2 | bf-540, the FIRST build (both targets): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `okWjE`, `cares_p1_x86j_mainP`, `okWE`, `cares_p1_x86_mainP` on [propext, Classical.choice, Quot.sound]; each main side's `#check`, counted in its own block: one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. | **HOLDS** |
| HP3 | bf-541: `saltbuild EXIT=1`, ONE error at **:29:74**; bf-542: `saltbuild EXIT=1`, ONE error at **:28:70**; each the walk's `decide`, as pinned and confirmed. | **HOLDS** |
| HP4 | `harness/headline_apps.py --sha c1dc547`: the hardened list (6 headlines) **6 GROUNDED, 0 UNGROUNDED**; the plain list (32) **7 GROUNDED, 25 UNGROUNDED** (base at 9159f9f: 6 and 26); a whole-line diff of the two plain censuses changes ONE row, `cares_p1_x86_value` UNGROUNDED → GROUNDED. Outputs: logs/ground-brownfield-x86{,-hardened}-c1dc547.out. | **HOLDS** |
| HP5 | 3 logs (bf-540..542) against the bound 4. `git diff --name-only --diff-filter=MDR d809ff3^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 5 new files: the control). | **HOLDS** |

**5 of 5 HOLD.**

## Noted for the queue (not done here)
The plain x86 list still has **25 UNGROUNDED** headlines (32 rows). Each is a published brownfield theorem with no closed
application in the library; a seat card says each wants one. Row 741's price should count them by
program beside the hardening price.
