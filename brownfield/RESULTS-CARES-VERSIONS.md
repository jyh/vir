# STATUS-vir row 709 step 6, S6e: RESULTS — the version theorem PROVED at the first build (5 of 5 HOLD)

Scored 2026-12-04 by the 167th vir head against PREDICTIONS-CARES-VERSIONS.md (pin e40c1bd). **`Brownfield.CV.cares_versions`
is PROVED** (Brownfield/GreenCaresVersions.lean, bf-398 `saltbuild EXIT=0`, 0 errors in both orders), for a name off the bug in
both domains:
- **p1 (1.11.0):** its count returns cntK, and its writer, run in a room of exactly cntK, ends in the post.
- **p2 (1.12.0):** its size returns z + 2, and its writer, run in a room of z + 2, ends in the SAME post (the bytes `enc` writes,
  and its return).
- A closed instance at "a" (bytes 97, 0) discharges every premise, and there the room is tight: 3 counted, 3 written.

| id | verdict | measured |
|---|---|---|
| SV1 | **HOLDS** | bf-398: `cares_versions` on `[propext, Classical.choice, Quot.sound]`; no `sorryAx`. |
| SV2 | **HOLDS** | Both examples elaborate with no error in bf-398: the instance at "a" (z = 1, output region at 64), and `cntK = 3 ∧ enc [97] = ([1, 97, 0], true)`. |
| SV3 | **HOLDS** | The first build is GREEN. |
| SV4 | **HOLDS** | **2 builds ≤ 4**: bf-398 (green), bf-399 (R1). R1 (`clear hoff;` at :38, pinned at 60e8846 before its run): `EXIT=1`, **exactly ONE error, at :38** (`Unknown identifier hoff`), as pinned. |
| SV5 | **HOLDS** | **60 lines**, unchanged. |

**STEP 6 IS DONE (S6a–S6e), and row 709 with it:** item 5 for the VERSIONS, each in its own room, off the bug. On the bug the
clause is needed: step 3 refutes p1's writer in p1's room at `\.`, and S6d's control shows 3 bytes needed against a count of 2.
Neither build was registered: each ran in the foreground, about a minute.
