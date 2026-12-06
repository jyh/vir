# PREDICTIONS — STATUS-vir row 762 stage 2: the AGENT-WRITTEN fix A1's COUNT value (`cares_count_a1_value`)

Pinned 2026-12-05 by the 181st vir head on local branch `brownfield-layer`, BEFORE the object below exists in Brownfield/ and
before its module build. A1's count (object-CARES/cares_count_a1.c) over T's `--layer --no-default --movechk` term
TL_cares_count_a1_mc returns `CRA1.cntA1` = 1 + lc s + [0 < z] (stage 3's count, the one `cares_rel_a1` bounds).

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_cares_count_a1.py, committed with this pin): GreenCaresCountV.lean's infrastructure, its loop
  lemma `k1` and its entry under 15 identifier renames (each count printed), its tail from `k10`, `k9`, `k7` by 15 listed
  replacements (each asserted once), the plain `k8` (the last byte's '.' test) with no counterpart; `kA7`'s byte test at i8
  (A1's `for.end` is `icmp ne i8 %11, 0`: `not_dec_true hc` / `dec_false hc` for the plain's `sext8_ne`/`sext8_eq` of them).
  The term-free names (`sK`, `PostK`, `lc`, `lc_cons_ne`, `lc_esc`) are opened from Brownfield.CK, not copied.
- **A measurement build of the dry file** (attempts/CountA1Probe.lean, bf-662, audit): `saltbuild EXIT=0`, 0 errors in both
  orders; `kA1` and `cares_count_a1_value` on [propext, Classical.choice, Quot.sound]. (So IJ-style "green at the first build" is
  not blind here: the probe was the dry file itself.)
- tools/open_census.py over the dry file: 0 findings.

## The object (this pin)
`Brownfield/GreenCaresCountA1V.lean` (220 lines, namespace Brownfield.CKA1) by `python3 -I tools/mk_cares_count_a1.py`.

## Predictions
| id | prediction |
|---|---|
| AC1 | The committed file is the dry file byte for byte (`cmp`), and attempts/CountA1Probe.lean is too. |
| AC2 | ONE module build (target `Brownfield.GreenCaresCountA1V`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file; `kA1`, `cares_count_a1_value` on [propext, Classical.choice, Quot.sound]; both closed controls elaborate (A1's count at `\.` is 3, the 1.11.0 count's LqC = 2). |
| AC3 | **The red** (attempts/GreenCaresCountA1MutC.lean, audit): line 208's control `cntA1 0 (byteF bC) zC = 3` → `= 2` (A1's count claimed to be the 1.11.0 count's at the bug input): **ONE error, at :208:72** (`decide` proves the proposition false); neither printed theorem reads `sorryAx`. |
| AC4 | Budget ≤ 3 logs at P2 beyond the probe bf-662 (the module build, the red, one spare). No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/ (`git diff --name-only --diff-filter=MDR <pin>^..HEAD`). |

## What would show this file wrong
an error in the module build that the audit did not show (an environment difference between the audit and the module); the red
at another site or more than once; this file edited after the object exists, except an addendum.
