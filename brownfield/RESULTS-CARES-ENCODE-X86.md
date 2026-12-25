# RESULTS — STATUS-vir row 722 cares_encode stage 4: the 1.11.0 writer's VALUE at x86 (PREDICTIONS-CARES-ENCODE-X86, pinned d7d1813)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_x86.py (d7d1813,
15:36:18); X86Ev and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before any build (64e091b,
15:36:18); bf-451, then bf-452.

**`S2BX.cares_p1_x86_value` is PROVED at the first build** (bf-451: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
X86Ev 3.5 s). Every terminating source run of c-ares 1.11.0's VULNERABLE writer's typed instance is matched, at some x86 step
count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s) as `bits 32`, or by a
resource exit, when name's first zero is at z inside its region, every label is shorter than 2^31, and q0 has room for z + 2.

| id | measured | verdict |
|---|---|---|
| WX1 | `wv_noFaultPV` GREEN, [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| WX2 | `cares_p1_x86_value` on the three axioms; one application of G and one rewrite by `wv_value_typed`. Hypotheses: hz0, hzL, hzero, hnz, hlab, hroom, the two regions, hnR and hqR, and G's own; no range hypothesis; the only region bound is Placed's on name's region. | **HOLDS** |
| WX3 | `STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.cares_p1_x86_value: IDENTICAL (the allowance fired 1 time(s))`. | **HOLDS** |
| WX4 | 1 build to green, 2 with the red, `ticket P2` each; `git diff --name-only --diff-filter=MDR d7d1813..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| WX5 | bf-452 (audit): `saltbuild EXIT=1`, **ONE error, at :85:13** ("Application type mismatch"); 0 elsewhere. | **HOLDS** |

**5 of 5 HOLD.** **c-ares 1.11.0's writer (cares_encode) is THROUGH x86:** stages 0a–4, 9 logs (bf-444 … bf-452), every proof
stage green at its first build, every pinned red at its pinned site. **All four of c-ares's functions are now through x86**
(cares_size_fixed, cares_count, cares_encode_fixed, cares_encode), the re-price's 30 + 2 + 9 = 41 logs against its 44–47 forecast
for the same reach (the corollary still to come).

**Next (the re-price's order): the version corollary at x86** (2–3 logs): for each version, its size function returns R and its
writer, in a region of length R, returns the same value `retC (enc s)` as the other version's, off the bug, the x86 counterpart of
row 709's `cares_versions`; template: row 705's Item5X86Up (`unesc_item5_x86`, a pair of the two x86 theorems).
