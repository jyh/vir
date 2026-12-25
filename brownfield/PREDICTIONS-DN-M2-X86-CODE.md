# PREDICTIONS-DN-M2-X86-CODE — STATUS-vir row 876, step C: M2's x86 code facts at the witness's instance (pinned before the builds)

Written 2026-12-07 by the 235th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1041 and bf-1042**, after one
declared probe, bf-1040 (not of record; its only use is the two needs its `#eval` printed). The step is PRICE-MUSL-M2-X86's
"M C B R G" step C, in v1.1.2's form (RESULTS-DN-X86-CODE: 4 HOLD and C1 HOLDS on every Lean clause, its needle clause FALSE as
worded). **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.**

## 1. Read before the pin
- **The instance stays D4** (S1b's census case P092, `def endD4/srcD4/spaceD4` = 11, 4, 2 in GreenDnJ.lean): it is IN M2's
  domain. DnSpecM2.lean's census case 103 is `dnOutM2 [3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5] 11 4 2 (dnBoundM2 4 2) = some (3,
  [128, 0]) := by decide +kernel`, v1.1.2's D4 result exactly. The price's "what would show this page wrong" item on D4 does not
  fire.
- **bf-1040, the probe** (`python3 -I tools/mk_code_dn_m2.py --probe attempts/CodeDnM2Probe.lean`, W's CodeUwProbe re-aimed by
  substitution, as v1.1.2's): `saltbuild EXIT=0`, 0 errors; `#eval` → `(18, [33], 1)`: main needs 18 words, the table's ONE body
  33 (v1.1.2's: 21 and 39). Its five axiom lines: `boundDnM2_lt`, `needMainDnM2`, `needTblDnM2` on `[propext]`; `hbytesDnM2` on
  `[propext, Quot.sound]`; `hcanonDnM2` on `[propext, Classical.choice, Quot.sound]`.

## 2. The objects
- `tools/mk_code_dn_m2.py` (new): tools/mk_code_dn.py by an EXACT ordered token rename (14 rules, each matched: ΓdnM2, eTyDnM2,
  X86OutDnM2, CodeDnM2, Brownfield.BBDM2, the probe's `Uw` → `DnM2`, the six fact names) and three prose edits.
- `attempts/CodeDnM2Probe.lean` (GENERATED `--probe`; bf-1040).
- `Brownfield/S2B/CodeDnM2.lean` (GENERATED `--log logs/bf-1040.log`): the probe's facts spliced, the needs' bounds 18 and 33.
- `attempts/CodeDnM2Red.lean` (GENERATED): the facts alone, ONE change, needTblDnM2's bound 32; the tool printed `RED-SITE 46:91`.

## 3. Predictions
| id | prediction |
|---|---|
| MC1 | bf-1041 `Brownfield.S2B.CodeDnM2`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, no Lean timeout or heartbeat ERROR (an `:L:C: error` naming either). Its 6 own axiom lines (`BBDM2` named in each): `boundDnM2_lt`, `needMainDnM2`, `needTblDnM2` on `[propext]`; `bytesDnM2_lt` and `hbytesDnM2` on `[propext, Quot.sound]`; `hcanonDnM2` on `[propext, Classical.choice, Quot.sound]`. |
| MC2 | Only after bf-1041 reads EXIT=0, bf-1042 `attempts/CodeDnM2Red.lean`: `saltbuild EXIT=1`, exactly ONE error in both orders, at **46:91**, "Tactic `decide` proved that the proposition … is false". No abort. |
| MC3 | `git diff --name-only --diff-filter=MDR <pin>^..HEAD` at scoring lists 0 files (the pin adds only). |
| MC4 | 3 logs for step C: bf-1040 (the probe), bf-1041, bf-1042 (v1.1.2's: 3). |
| MC5 | After the builds, a fresh regeneration into scratch (`--probe`, then `--log logs/bf-1040.log`) is `cmp` 0 against the committed three. |

## What would show it wrong
- A green `decide +kernel` failing or exhausting at M2's code (then the facts take CodeWj's `maxHeartbeats`, by addendum).
- The red's error elsewhere than needTblDnM2's `decide`, or an abort (EXIT=134): the bound is not the one the kernel checks.
