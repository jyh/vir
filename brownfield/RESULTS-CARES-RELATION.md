# row 709 step 6, S6d: RESULTS — the relation off the bug PROVED (5 of 5 HOLD)

Scored 2026-12-04 by the 167th vir head against PREDICTIONS-CARES-RELATION.md (pin 93b5b26). **`Brownfield.CR.cares_rel` is
PROVED** (Brownfield/GreenCaresRel.lean, bf-396 `saltbuild EXIT=0`, 0 errors in both orders): for any name, fn and z, if the
name is off the bug (`¬ endsEscL (bsR name fn z 0)`), then `(enc (bsR name fn z 0)).1.length ≤ cntK name fn z`. The bytes p1's
writer writes fit in p1's own count. `cntK_eq` holds for EVERY z with no premise: p1's count is `cntL` of the name's bytes.

| id | verdict | measured |
|---|---|---|
| SR1 | **HOLDS** | bf-396's four `#print axioms` lines: `rel_main`, `enc_le`, `cares_rel` on `[propext, Classical.choice, Quot.sound]`; `cntK_eq` on `[propext, Quot.sound]`. No `sorryAx`. |
| SR2 | **HOLDS** | The closed control on the bug elaborates with no error in bf-396: on `\.` the writer writes 3 bytes, `cntL` gives 2, and `endsEscL` holds. |
| SR3 | **HOLDS** | The first build, bf-395, had `EXIT=1` with ONE error, at risk site (b): rel_main's no-separator branch (:152, `omega`). `List.length_cons` left `[].length` as an atom because the simp set lacked `List.length_nil`. One simp argument was changed (9d3f9ba), and bf-396 was green. |
| SR4 | **HOLDS** | **3 builds ≤ 5**: bf-395 (red, SR3), bf-396 (green), bf-397 (R1). R1 (`clear hb;` at :143, pinned at 280c6de before its run): `EXIT=1`, **exactly ONE error, at :143** (`Unknown identifier hb`), as pinned. |
| SR5 | **HOLDS** | **230 lines**, unchanged by the fix (one argument on one line). |

Logs: bf-395 and bf-397 had their one `trace: .> LEAN_PATH=` line removed (a home path), and each was gated on a zero count of
home paths before its commit; bf-396 carried none. bf-395, bf-396 and bf-397 each ended in about a minute, before a registry row
could be written (the registry refuses a liveness probe that already reads dead), so none of the three has a row. The verdict of
each is in its log.

**NEXT, S6e, the version theorem:**
- p1: `cares_count_value` (room cntK), with this file's bound and `cares_p1_value_tight` in a room of cntK;
- p2: `cares_size_value` (z + 2), with `cares_fixed_value_tight`.
- Both state ONE post, off the bug.

*Row 1115 (2026-12-22): the other half, ON the bug, is `enc_on` in `Brownfield/GreenCaresOn.lean`: the specification accepts the name, its bytes are one more than the count, and the last is a 0 (`RESULTS-CARES-OWN.md`).*
