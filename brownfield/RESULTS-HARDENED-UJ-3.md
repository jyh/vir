# RESULTS — STATUS-vir row 745, D6's stage 4a: the HARDENED sudo FIXED loop through x86 (pinned e73c1d0)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (e73c1d0); the
objects, committed before any build (8358850); bf-588 (green); ADDENDUM 1, the red and bf-588's log (02bb563); bf-589 (the red).

**sudo 1.9.5p2's unescape loop over packed arguments, translated with unwritten reads FAULTING, reaches x86 with its value:
`S2BX.unesc_x86j` is the plain `unesc_x86` plus ONE premise, `hbyte` (every cell of from's region a byte), the same conclusion.**
Every stage of D6's chain (0a–4a) is a rename of its plain stage plus `hbyte` threading, 8 byte facts at L2, `vrunVJ`/`vrunRSNJ`
for the steppers, and ONE disclosed heartbeat budget (stage 3's `y12R`, RESULTS-HARDENED-UJ-2).

| id | measured | verdict |
|---|---|---|
| HU18 | InstUj and X86Uj byte-equal to the dry run (`cmp` 0 each, before 8358850). | **HOLDS** |
| HU19 | bf-588 (target X86Uj) is the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `unesc_x86j`'s statement = `unesc_x86`'s plus the `hbyte` binder (scratch stmt_diff.py: the name, one insert); `unesc_cvj_compiled`, `uj_noFaultP`, `unesc_x86j` on [propext, Classical.choice, Quot.sound]; X86Uj declares no `args_of_seg`. | **HOLDS** |
| HU20 | bf-589 (audit, `hbyte` dropped from the application of `unesc_cvj_compiled`): `saltbuild EXIT=1`, **ONE error, at :82:122**, as ADDENDUM 1 placed it. | **HOLDS** |
| HU21 | 2 logs (bf-588, bf-589) against the bound 3. `git diff --name-only --diff-filter=MDR e73c1d0^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## D6 hardened, whole (stages 0a–4a)
| pin | stage | objects | verdicts | logs |
|---|---|---|---|---|
| UJ-0 | 0a–0d | TL_unesc_packed_fixed_mcvj, UnescD6CvjProbe, GreenUnescD6CvJ{,V1,V2} | 8 / 8 | bf-580, 581 |
| UJ-1 | 1 + 2 | TypedUj, StaticsUj, EnvUj, TransferUj | 5 / 5 | bf-582, 583 |
| UJ-2 | 3 | SrcUj (`y12R` under a disclosed 400000), SrcTypedUj | 2 / 4 | bf-584 … 587 |
| UJ-3 | 4a | InstUj, X86Uj | 4 / 4 | bf-588, 589 |

10 logs against D6's 5–11 (UJ-0's price section). Not done: the closed witness and main side of `unesc_x86j` (with the trio's
witnesses), p1, the version theorem, m2, and the hardened headline list.
