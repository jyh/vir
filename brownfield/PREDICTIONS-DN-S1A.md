# PREDICTIONS-DN-S1A — STATUS-vir row 843, S1a: the SPEC of musl v1.1.2's `__dn_expand`, checked against the native binary (pinned before its build)

Written 2026-12-06 by the 208th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**
Row 843 is PRICE-MUSL-DN-0B's stage S1 (2–4 logs). It is cut in two, as the W twin's was (S1, S1B):
- **S1a, this file:** the spec, with every census case as a closed example.
- **S1b, next:** the state skeleton from T's layout, the precondition (B1 stated), the postcondition, and closed examples at
  D1/D2/D3. It includes the measurement of what each of B1–B4 adds to the typing.

**B1's ASSUMED contract** binds every statement: `end` and `src` are offsets into base's region, with 0 ≤ src ≤ end = the
message's length. The spec takes them as Int offsets into `msg`, whose offset 0 is `base`.

## Measured before the pin (no Lean)
- **Template question (PRICE-MUSL-DN-0B ADDENDUM 1, d1242740):** the copy body b22 is strlcpy's while.body under a derived
  map, with 2 differing steps per arm. S2 moves to 4 logs.
- **The mirror against the native binary:** `tools/dn_spec.py --native` reads 611 cases, 0 disagree
  (object-MUSL/dn-spec-843.out).
  - The cases are dn_census.py's 11 TARGETED and 600 POPULATION cases, v2 under ASan -O0.
  - The comparison is the return value and every one of dest's `space` cells.
  - The mirror never wrote past `space`.
- **The control:** the mirror with the clamp at 256 disagrees on exactly 2 cases, T3 and T4: the census's CLAMP class (rc 1).
  So the check can fail, and fails where the clamp matters.

## The objects
- **`tools/dn_spec.py`**: the mirror, `--native` (with `--mutant clamp256`), and `--lean`. The `--lean` generator:
  - refuses unless the three head examples are the native outputs of T1, T6 and T2;
  - refuses any case that is not a native RET.
- **`Brownfield/DnSpec.lean`** (generated; 1,982 lines, 208,511 B):
  - `walk`: structural recursion on the iteration count, so no `termination_by`;
  - `dnSpec`;
  - `dnDest`: the written cells, then 0xAA;
  - `dnOut`;
  - three examples at the witness stores `msgD1`/`msgD2`/`msgD3` (Brownfield.DNW);
  - 611 census examples, each `dnOut msg end src space = (native return, native dest cells)` by `decide +kernel`. 88 of them
    (a message or dest longer than 64) carry `set_option maxRecDepth 200000 in`.
- **`attempts/DnSpecRed.lean`**: three examples at the D stores, each with one value changed from the native output:
  - R1: D2's return 4;
  - R2: D1's dot written as 0;
  - R3: D3's return 0.
- **`object-MUSL/dn-spec-843.out`**: the two `--native` runs.

## Predictions
| id | prediction |
|---|---|
| DS1 | `Brownfield/DnSpec.lean` equals a fresh `--lean` regeneration into a scratch path (`cmp` 0). |
| DS2 | bf-948, `PRIO=P1 ./logged-build.sh bf-948 Brownfield.DnSpec`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 home paths. |
| DS3 | If DS2 fails, it fails as a RESOURCE limit (maxRecDepth, deep recursion, heartbeats) at a large example, never as a false example. A false example would mean the Lean text and the mirror differ on a case the mirror and native agree on: a transcription finding, recorded as such. |
| DS4 | **The control.** bf-949, `PRIO=P1 ./logged-build.sh bf-949 attempts/DnSpecRed.lean`, ends with `saltbuild EXIT≠0`, with exactly 3 errors, one at each of R1, R2, R3. Each is ``Tactic `decide` proved that the proposition … is false``. There is no abort. |
| DS5 | 2 logs (bf-948, bf-949), inside S1's priced 2–4. |
| DS6 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files: the pin commit adds its five files and modifies nothing. |

## What would show the design wrong
- A census example that needs anything but `decide +kernel` (a WF definition would stop reduction; `walk` is structural).
- The spec disagreeing with T's interpreter where native and the mirror agree. That would be a finding for S1b's
  postcondition, not a defect of this spec. T's agreement with native on all 611 cases is RESULTS-T-LIVELOAD's.
