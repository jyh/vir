# RESULTS — STATUS-vir row 765: the AGENT-WRITTEN c-ares fix A1 over its HARDENED term (pinned 49d521f)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: T's print and the generator, the measurement build of
the dry file (bf-670) and the pin (49d521f); the object (155134c) and its module build bf-671; the red, committed before its build
(2a06bab), and bf-672 (its log in the commit with this file).

**A1's packet holds over the hardened term, with one byte premise.** Over T's `--poison-join --movechk --cap-var` term of
object-CARES/cares_count_a1.c (TL_cares_count_a1_mcvj, closed by its cap):
- `cares_count_a1_cvj_value`: from name's first zero at z and cntA1 < 2^31, with `hbyte` (every cell of name's region a byte),
  A1's count returns the i32 word cntA1, name unchanged: `cares_count_a1_value`'s claim plus `hbyte`, last.
- `cares_versions_a1_j`: on EVERY name, the bug's included, A1 and 1.12.0 each size and write with ONE post over the hardened
  instances: `cares_versions_a1`'s claim plus `hbyte`, last. Closed instances off the bug ("a") and at the bug's witness `\.`.

| id | measured | verdict |
|---|---|---|
| AJ1 | Brownfield/GreenCaresA1J.lean is the dry file and attempts/CaresA1JProbe.lean byte for byte (`cmp`, both rc 0; 294 lines). | **HOLDS** |
| AJ2 | bf-671: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file (`Built Brownfield.GreenCaresA1J (2.4s)`); `eKA1j'_eq` on [propext]; `kA1`, `kA7`, `cares_count_a1_cvj_value`, `cares_versions_a1_j` on [propext, Classical.choice, Quot.sound]; the three closed instances elaborated. | **HOLDS** |
| AJ3 | tools/check_a1j_twins.py on the committed object: 2/2 (`cares_count_a1_cvj_value` = `cares_count_a1_value`'s 8 binder groups + `hbyte` last; `cares_versions_a1_j` = `cares_versions_a1`'s 10 + `hbyte` last, names and types whitespace-normalised); its `--selftest` reds both plants. | **HOLDS** |
| AJ4 | bf-672 (audit; kA7's two byte facts deleted, lines 86–87, nothing else): `saltbuild EXIT=1`, **ONE error, at :87:23** (`Application type mismatch`, the second `rfl` of kA7's `ite_cases`), counted in both orders (1 and 0; the plain `grep -c error` reads 1); `eKA1j'_eq` and `kA1` without `sorryAx`; `kA7`, `cares_count_a1_cvj_value`, `cares_versions_a1_j` read `sorryAx`. | **HOLDS** |
| AJ5 | 2 logs (bf-671, bf-672) beyond the probe bf-670, against the bound 3, all at P2. `git diff --name-only --diff-filter=MDR 49d521f^..HEAD` from the toplevel lists 0; with `A` added it lists the 10 new files (the control). | **HOLDS** |

**5 of 5 HOLD.** (AJ2 was not blind: the probe bf-670 built the same bytes as an audit; the pin said so.) Row 765 whole: 3 logs
(bf-670..672), one file, one pin.

## What it says, and what it does not
- The hardening and the agent's fix compose as two independent deltas on text: 1.11.0's hardened count (row 735) under the A1
  delta row 762 used on the plain count gave a file that built at its first try. A1 removes block 8 (the last byte's '.' test),
  and with it a READ: A1's hardened term has four poison statements, 1.11.0's five.
- The red shows block 7 still needs its byte fact after A1 changed its test from a sign-extended i32 compare to an i8 compare:
  the stepper cannot discharge the read's statement from the ∀-premise `hbyte` alone (its omega does not instantiate it).
- The versions theorem needs no domain clause, as at L2 plain: the hardened composition adds only `hbyte`.
- L2 only. The x86 layer for A1 (hardened or plain) is not built here.
