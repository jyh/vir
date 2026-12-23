# RESULTS — STATUS-vir row 744 step 3: strlcpy and adler grounded (pinned 3c0ae26)

Scored by the 176th vir head on local branch `brownfield-layer`. The order: the probe bf-564; the pin with its red generator
(3c0ae26); the objects and reds, committed before any build (8bec6e7); ADDENDUM 1, GT1's census and the reds' sites
(0a4d44c); bf-565 (green); bf-566 and bf-567 (the reds); the logs (89926e5); the censuses at 89926e5.

**Three more plain x86 headlines have a closed application, each with its main side: the list reads 23 GROUNDED, 9
UNGROUNDED.** `strlcpy_x86` and `strlcpy_x86_of_gen` at dsize = 4 on step 1's store (src "a", dst the 16-cell zero region),
on a machine that writes strlcpy's argument order; `adler_x86` at adler = 1, len = 2 on row 725's witness, reused whole. Each
x86 run reaches `done` with words VRel-related to the value bf-564 measured from the source run (strlen 1; Adler-32 of [97, 0]
from 1 = 12,845,154). Every byte fact was written as an exact count plus a small bound from the first draft; both reds failed
cleanly.

| id | measured | verdict |
|---|---|---|
| GT1 | `tools/open_census.py` over the two objects (empty dry dir): **0 findings**, index 4,688. `tools/mk_ground3_reds.py --check`: EQUAL for both reds, each `cmp`-equal to the dry run and one line from its object. | **HOLDS** |
| GT2 | bf-565, the FIRST build (both targets): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all eleven `#print axioms` lines within [propext, Classical.choice, Quot.sound] (the two counts on [propext]); each main side's `#check`, counted in its own block: one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. | **HOLDS** |
| GT3 | bf-566: `saltbuild EXIT=1`, ONE error at **:63:74** (`driverCall_st`'s `words` arm `| 3, _`); bf-567: `saltbuild EXIT=1`, ONE error at **:41:19** (`bytesAd_lt`'s small `decide`); no `Stack overflow` in either. | **HOLDS** |
| GT4 | `harness/headline_apps.py --sha 89926e5`: plain **23 GROUNDED, 9 UNGROUNDED, 0 OPEN**; against 0c14b48 EXACTLY three whole lines change, each UNGROUNDED → GROUNDED (`strlcpy_x86`, `strlcpy_x86_of_gen`, `adler_x86`), the other 29 unchanged; the hardened table identical. Outputs: logs/ground-brownfield-x86{,-hardened}-89926e5.out. | **HOLDS** |
| GT5 | 3 logs (bf-565..567) against the bound 5. `git diff --name-only --diff-filter=MDR 3c0ae26^..HEAD -- '*.lean' tools/` (from brownfield/) lists **0**; the `A` filter lists 6 (the control: the two objects, two reds, the probe and the tool). | **HOLDS** |

**5 of 5 HOLD.**

## Limits
One input per program. The adler witness's `hb0` premise is vacuous at len = 2 (it constrains len = 1 only); the witness says
nothing about it.

## The nine left (step 4 onward)
The sudo unescape family (7: `unesc_x86`, `unesc_x86_vT`, `unesc_item5_x86`, `unesc_x86_of_gen`, `unesc_p1_x86_value`,
`unesc_m2_x86`, `unesc_m2_x86_value`) orders its regions and driver arguments exactly as strlcpy does ([scaleLay fr, Lf,
scaleLay ua, Lu], packed args first), so X86WitSt's machine serves it with fr = "a" packed as one argument (`Seg … 0 [1]`).
`crc32_x86` and `crc32_x86_of_gen` need a 256-cell table region with the CRC table's values, which no witness has yet (a
lookup lemma for a store built by inserting 256 values).
