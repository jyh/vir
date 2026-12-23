# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 4: the writer's VALUE at x86 (PREDICTIONS-CARES-ENCODE-FIXED-X86, pinned eab80d2)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_fixed_x86.py
(eab80d2, 15:18:35); X86Fv and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before any build
(634d7c4, 15:18:35); bf-442, then bf-443.

**`S2BX.cares_fixed_x86_value` is PROVED at the first build** (bf-442: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
X86Fv 2.0 s, 4.2 s wall). Every terminating source run of c-ares 1.12.0's writer's typed instance is matched, at some x86 step
count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s) as `bits 32`, or by a
resource exit, when name's first zero byte is at z inside its region, z < 2^64, and q0's region has room for z + 2 bytes.

| id | measured | verdict |
|---|---|---|
| EX1 | `fv_noFaultPV` GREEN, [propext, Classical.choice, Quot.sound], kv_noFaultPV's proof text after the tool's map. | **HOLDS** |
| EX2 | `cares_fixed_x86_value` on the three axioms; one application of G and one rewrite by `fv_value_typed`; no new lemma. Hypotheses: hz0, hzL, hzero, hnz, hz64, hroom, the two regions (hP), hnR and hqR, and G's own; no range hypothesis; the only region bound is Placed's on name's region (for stage 3); nothing bounds q0's length but hroom. | **HOLDS** |
| EX3 | `STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.cares_fixed_x86_value: IDENTICAL (the allowance fired 1 time(s))`. | **HOLDS** |
| EX4 | 1 build to green (≤ 2), 2 with the red (≤ 3), `ticket P2` each, committed sources; `git diff --name-only --diff-filter=MDR eab80d2..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| EX5 | bf-443 (audit): `saltbuild EXIT=1`, **ONE error, at :85:13** ("Application type mismatch", the `h` of the final `exact ⟨mm, h⟩`); 0 elsewhere, fv_noFaultPV included. The value rewrite is load-bearing. | **HOLDS** |

**5 of 5 HOLD.** The bank's named alternative (the no-fault half from the separate safety triple `cares_fixed_cv_safe`) was not
needed: the value triple's safety half served, as X86Kv's and X86Up's did. Disclosed: bf-443 finished (2.6 s) before its registry
write, so it was never registered, as bf-431 at the 170th head.

**c-ares 1.12.0's writer (cares_encode_fixed) is THROUGH x86:** stages 0a–4, 12 logs (bf-432 … bf-443), every proof stage green
at its first build except 0b's (bf-433, the unplanned `Ambiguous` red), every pinned red at its pinned site. With row 722's two
size functions, three of c-ares's four functions are through x86, as the re-price (PRICE-CARES-ITEM5-X86 ADDENDUM 1) priced.

**Next (the re-price's order):** cares_encode (1.11.0, the VULNERABLE writer) by ports of this chain. Its block map differs in
len's width only (block 14's checked `len++` by SrcRW's `srcR_mopW`); its L2 value is tight only (`cares_p1_value_tight`). Then the
version corollary at x86.
