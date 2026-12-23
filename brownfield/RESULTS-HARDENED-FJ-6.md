# RESULTS — STATUS-vir row 738, the fixed writer's stage 4a, and its chain WHOLE: the HARDENED writer through x86 (pinned 101eca2)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (101eca2); X86Fj derived, committed
before its build (6dfaf79); bf-519 (green); ADDENDUM 1 and the red (7eace29); bf-520 (the red).

**c-ares 1.12.0's writer, translated with unwritten reads FAULTING, is proved through x86:** `cares_fixed_x86j_value` is the plain
`cares_fixed_x86_value` (G at the instance, one rewrite by the value) with ONE more premise, `hbyte`.

| id | measured | verdict |
|---|---|---|
| HX1 | X86Fj byte-equal to the dry run (`cmp` 0); bf-519, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the statement differs from the plain one (names normalised) by exactly the `hbyte` binder (`diff`); `fj_noFaultPV` and `cares_fixed_x86j_value` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HX2 | bf-520 (audit, `hbyte` dropped from `fj_noFaultPV`'s application): `saltbuild EXIT=1`, **ONE error, at :32:103**, as ADDENDUM 1 placed it. | **HOLDS** |
| HX3 | 2 logs (bf-519, bf-520) against the bound 3. `git diff --name-only --diff-filter=MDR 101eca2^..HEAD` lists 0 files of any kind. | **HOLDS** |

**3 of 3 HOLD.**

## The fixed writer's chain WHOLE (stages 0a–4a)
| stage | objects | results | logs |
|---|---|---|---|
| 0a+0b | TL_cares_encode_fixed_mcvj, CaresEncodeFixedCvjProbe, GreenCaresFixedCvJ (safety) | FJ-0 6/6 | bf-507, 508 |
| 0c–0e | GreenCaresFixedCvJV1, V2 (value), VT (tight value) | FJ-1..3 12/12 | bf-509..514 |
| 1+2 | TypedFj, StaticsFj, EnvFj, TransferFj | FJ-4 5/5 | bf-515, 516 |
| 3 | SrcFj, SrcTypedFj | FJ-5 4/4 | bf-517, 518 |
| 4a | X86Fj | FJ-6 3/3 | bf-519, 520 |

**30 of 30 predictions HOLD; 14 logs** (7 green, 7 pinned reds), every object GREEN at its first build, every red at its placed site.
Every claim is the plain one plus `hbyte` (stage 3: plus nothing); the new proof text is 31 one-line byte facts; everything else is
renames, the row-736 steppers and `hbyte` passed along, each derivation a committed tool. PRICE-HARDENED-WRITERS ADDENDUM 1 priced the
fixed writer at 13–22: 14 spent. **Not done:** a closed witness and the main side (row 739, the versions composition) and the 1.11.0
writer (GreenCaresEncCv and its V1, V2, VT; stages 1–4a), by these tools under the `Ev` → `Ej` renames.
