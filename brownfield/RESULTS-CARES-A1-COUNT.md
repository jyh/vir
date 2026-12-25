# RESULTS — STATUS-vir row 762 stage 2: the AGENT-WRITTEN fix A1's COUNT value (pinned 9b617a6)

Scored by the 181st vir head on local branch `brownfield-layer`. The order: the generator, the measurement build of the dry file
(bf-662) and the pin (9b617a6); the object, the red and both logs (the commit after this file's).

**A1's count returns `cntA1`** (`cares_count_a1_value`): over T's unmodified `--movechk` term of object-CARES/cares_count_a1.c,
from name's first zero at z and the domain cntA1 < 2^31, the run returns the i32 word 1 + lc s + [0 < z], name unchanged. With
stage 3's `cares_rel_a1` (|(enc s).1| ≤ cntA1 for every name), the writer in A1's room needs nothing but the name's premises.

| id | measured | verdict |
|---|---|---|
| AC1 | Brownfield/GreenCaresCountA1V.lean is the dry file and attempts/CountA1Probe.lean byte for byte (`cmp`, both rc 0; 220 lines). | **HOLDS** |
| AC2 | bf-663: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file (`Built Brownfield.GreenCaresCountA1V (1.9s)`); `kA1`, `cares_count_a1_value` on [propext, Classical.choice, Quot.sound]; both controls elaborated. | **HOLDS** |
| AC3 | bf-664 (audit; line 208's `= 3` → `= 2`, columns unchanged): `saltbuild EXIT=1`, **ONE error, at :208:72** (`Tactic decide proved that the proposition … is false`), as pinned; `kA1`, `cares_count_a1_value` read no `sorryAx`. | **HOLDS** |
| AC4 | 2 logs (bf-663, bf-664) beyond the probe bf-662, against the bound 3, all at P2. No file that existed before the pin is modified under `'*.lean'` or brownfield/tools/ (`--diff-filter=MDR 9b617a6^..HEAD` lists 0). | **HOLDS** |

**4 of 4 HOLD.** (AC2 was not blind: the probe bf-662 built the same bytes as an audit; the pin said so.)

## What it says, and what it does not
- The port changed only the tail: 15 renames carried the dispatcher, the loop `k1` and the entry; `kA7`'s byte test at i8 was the
  one new step (A1's `for.end` compares the byte with 0 at i8, where 1.11.0's sign-extends to i32 first), and the plain `k8` (the
  test the bug lives in) has no counterpart. That is the agent diff's one code line, seen in the proof.
- The red is a control's, not the theorem's: it shows A1's count differs from 1.11.0's exactly at the bug input (3 against 2).
