# RESULTS — STATUS-vir row 738, the 1.11.0 writer's stage 4a: the HARDENED writer through x86 (pinned e071cfe)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (e071cfe); the two objects,
committed before any build (4260586); bf-531 (green); ADDENDUM 1 and the two reds; bf-532 and bf-533 (the reds).

**c-ares 1.11.0's hardened writer computes its value through x86, in both rooms, under the plain hypotheses and `hbyte`.**
`S2BX.cares_p1_x86j_value` (room z + 2) and `S2BX.cares_p1_x86j_value_tight` (the tight room |(enc s).1| ≤ Lq, the one row 709's
versions composition gives this writer) are the plain claims plus `hbyte`, composed by the same G instance over the hardened stage
0–3 objects; the new text is five `hbyte` lines per file.

| id | measured | verdict |
|---|---|---|
| HN1 | Both files byte-equal to the dry run (`cmp` 0); bf-531, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `wj_noFaultPV`, `cares_p1_x86j_value`, `wj_noFaultPVT`, `cares_p1_x86j_value_tight` on [propext, Classical.choice, Quot.sound]. Each claim's statement, flattened with the names normalised, is the plain one with exactly the `hbyte` binder added. (My first comparison read False for both: its normaliser did not map `wjTr` back to `wvTr`; the difference was that one character. Mapped back, True for both. Disclosed here.) | **HOLDS** |
| HN2 | bf-532 (audit, `hbyte` dropped from `wj_noFaultPV`'s application): `saltbuild EXIT=1`, **ONE error, at :32:100**, as ADDENDUM 1 placed it. | **HOLDS** |
| HN3 | bf-533 (audit, `hbyte` dropped from `wj_noFaultPVT`'s application): `saltbuild EXIT=1`, **ONE error, at :31:106**, as placed. | **HOLDS** |
| HN4 | 3 logs (bf-531..533) against the bound 4. `git diff --name-only --diff-filter=MDR e071cfe^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 5 new files: the control). | **HOLDS** |

**4 of 4 HOLD.**

## Row 738 WHOLE: both hardened c-ares writers through x86
- **The 1.11.0 writer** (this head): RESULTS-HARDENED-EJ-0..5, **27 of 27 HOLD, 13 logs (bf-521..533)**, every object green at its
  FIRST build, every one of the 7 reds at its placed site. New proof text: 20 one-line byte facts (stage 0: V1 5, V2 6, VT 9) and
  `hbyte` binders and arguments; no hand step for any poison statement; every other line is a rename. The price (PRICE-HARDENED-
  WRITERS ADDENDUM 1) said 10–19 logs for this writer: 13.
- **The fixed (1.12.0) writer** (the 174th head): RESULTS-HARDENED-FJ-0..6, 30 of 30, 14 logs (bf-507..520).
- **Both writers: 57 of 57 predictions, 27 logs** against the re-priced 23–41.
- One shape the fixed writer did not have: the 1.11.0 writer's x86 TIGHT value (X86TightEj), the one its versions composition uses.
- Not done here (row 739): the hardened versions composition, its closed witness and main side, and the x86j census
  (HEADLINES-BROWNFIELD-X86-HARDENED.tsv lists the x86j theorems at 930c954, before either writer; it is re-run there).
