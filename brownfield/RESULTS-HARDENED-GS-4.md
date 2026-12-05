# RESULTS — STATUS-vir row 744 step 4: sudo's unescape family grounded (pinned 0a628dd)

Scored by the 176th vir head on local branch `brownfield-layer`. The order: the probes bf-568 and bf-569; the pin with its red
generator (0a628dd); the object and red, committed before any build (7c46859); ADDENDUM 1, GU1's census and the red's site
(f5f7908); bf-570 (green); bf-571 (the red); the logs (b5c1835); the censuses at b5c1835.

**All seven sudo unescape headlines (CVE-2021-3156, D6) have a closed application: the plain x86 list reads 30 GROUNDED, 2
UNGROUNDED.** The three terms (the shipped fix p2, the vulnerable p1 off the bug, the mutant m2) each run at "a" packed as one
argument, size = 4, on step 3's strlcpy machine, reused unchanged; each term's x86 run reaches `done` (three main sides);
`unesc_item5_x86`, the version theorem, is taken at both its p1 and p2 runs.

| id | measured | verdict |
|---|---|---|
| GU1 | `tools/open_census.py` over the object (empty dry dir): **0 findings**, index 4,755. `tools/mk_ground4_red.py --check`: EQUAL; the red `cmp`-equal to the dry run, one line from the object. | **HOLDS** |
| GU2 | bf-570, the FIRST build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all eight `#print axioms` lines within [propext, Classical.choice, Quot.sound] (`segUn` on [propext, Quot.sound]; `noBugUn` and the three counts on [propext]); each main side's `#check`, counted from its line to the next message: one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy` (a fixed 7-line window first read p1's block as 2, because it ran into the next `#check`; re-counted by block, and step 3's two blocks re-counted the same way: unchanged). | **HOLDS** |
| GU3 | bf-571: `saltbuild EXIT=1`, ONE error at **:89:19** (`bytesUm_lt`'s small `decide`), no `Stack overflow`. | **HOLDS** |
| GU4 | `harness/headline_apps.py --sha b5c1835`: plain **30 GROUNDED, 2 UNGROUNDED, 0 OPEN** (left: `crc32_x86`, `crc32_x86_of_gen`); against 89926e5 EXACTLY seven whole lines change, each UNGROUNDED → GROUNDED (the seven named), the other 25 unchanged; hardened identical. Outputs: logs/ground-brownfield-x86{,-hardened}-b5c1835.out. | **HOLDS** |
| GU5 | 2 logs (bf-570, bf-571) against the bound 4. `git diff --name-only --diff-filter=MDR 0a628dd^..HEAD -- '*.lean' tools/` (from brownfield/) lists **0**; the `A` filter lists 5 (the object, the red, two probes, the tool). | **HOLDS** |

**5 of 5 HOLD.**

## Limits
One input: "a" as a single argument, which hits no bug (`NoBug` holds), so the version theorem's two runs agree trivially
there; the witness shows the premises jointly satisfiable and both runs reached, nothing about inputs that end in a backslash.
