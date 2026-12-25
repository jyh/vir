# RESULTS — STATUS-vir row 722 cares_encode stage 4, the TIGHT variant (PREDICTIONS-CARES-ENCODE-X86-TIGHT, pinned 9a2f3a3)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_x86_tight.py
(9a2f3a3, 15:38:37); X86TightEv and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before any build
(525b3e0, 15:38:37); bf-453, then bf-454.

**`S2BX.cares_p1_x86_value_tight` is PROVED at the first build** (bf-453: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; 1.2 s): the compiled 1.11.0 writer returns retC (enc s) in a TIGHT room, |(enc s).1| ≤ Lq, the room row 709's version
theorem gives it (Lq = cntK).

| id | measured | verdict |
|---|---|---|
| WY1 | `wv_noFaultPVT` GREEN from the TIGHT triple's safety half, [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| WY2 | `cares_p1_x86_value_tight` on the three axioms; one application of G, one rewrite by `wv_value_typed_tight`; WX2's hypotheses with `hOutL` for `hroom`. | **HOLDS** |
| WY3 | `STMT-ID … cares_p1_x86_value_tight: IDENTICAL (the allowance fired 1 time(s))`. | **HOLDS** |
| WY4 | 1 build to green, 2 with the red, `ticket P2`; `git diff --name-only --diff-filter=MDR 9a2f3a3..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| WY5 | bf-454 (audit): `saltbuild EXIT=1`, **ONE error, at :84:13**; 0 elsewhere. | **HOLDS** |

**5 of 5 HOLD.** Disclosed: bf-453 ended (1.2 s) between its pid lookup and its registry write; the registry refused the dead pid,
so it was never registered (as bf-443 and bf-446 at this head).

**Next: the version corollary at x86** (row 709's `cares_versions` at x86): four x86 theorems paired, each at its own layout:
`cares_count_x86_value` (cntK) with `cares_p1_x86_value_tight` at Lq = cntK (the tight room from `cares_rel` off the bug,
`¬ endsEscL`), and `cares_size_x86_value` (z + 2) with `cares_fixed_x86_value` at Lq = (z + 2).toNat; the one value `retC (enc s)`.
