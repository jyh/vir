# RESULTS — STATUS-vir row 745, D6's stages 0a–0d: the HARDENED sudo FIXED loop's term, its SAFETY and its VALUE (pinned 4aa600c)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (4aa600c); the objects
(T's print, then tools/mk_unesc_d6_cvj.py) and bf-580's log (4f4b434); ADDENDUM 1 and the red (3702218); bf-581 (the red).

**sudo's shipped fix (1.9.5p2's unescape loop over packed arguments, D6), translated with unwritten reads FAULTING, is memory-safe
and has its value at L2.** `UJ.unesc_packed_cvj_safe` and `UJ.unesc_packed_cvj_value` are the plain `unesc_packed_cv_safe` (SD1)
and `unesc_packed_cv_value` (DX1) plus ONE premise, `hbyte`: every cell of from's region holds a byte. The loop's 8 poison
statements are stepped by `vrunVJ` with no hand step; the new proof text is 8 one-line byte facts (4 per file that reads) and
`hbyte` passed at 10 calls. As in the c-ares writers, every read's bound was already in context where the stepper met it.

| id | measured | verdict |
|---|---|---|
| HU1 | TL_unesc_packed_fixed_mcvj byte-equal to the scratch print (`cmp` 0): 8 statements, 23 loads, 8 stores, 0 `FAULT`. | **HOLDS** |
| HU2 | bf-580: `wf_uj`, `fn_uj`, `ok2_uj`, `wf_uj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HU3 | bf-580: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `unesc_packed_cvj_safe`'s statement differs from the plain claim's by exactly the `hbyte` binder and the name (scratch stmt_diff.py: one insert, one rename); `d1` and the claim on [propext, Classical.choice, Quot.sound], `eUj'_eq` on [propext]; `letIteT` appears 0 times in the file. | **HOLDS** |
| HU4 | bf-580: GreenUnescD6CvJV1 built (3.5 s); `d10V`, `d3V` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HU5 | bf-580: GreenUnescD6CvJV2 built (2.3 s); `unesc_packed_cvj_value`'s statement differs from the plain value claim's by exactly the `hbyte` binder and the name (the same check); `d1V` and the claim on the three axioms. bf-580 (target `Brownfield.GreenUnescD6CvJV2`) was the first build of all four files. | **HOLDS** |
| HU6 | bf-580 is the first build and has no error anywhere (the heartbeat risk in d3/d3V did not fire). | **HOLDS** |
| HU7 | bf-581 (audit, d3's `hbo1` deleted): `saltbuild EXIT=1`, **ONE error, at :154:29** (`Application type mismatch`), as ADDENDUM 1 placed it. | **HOLDS** |
| HU8 | 2 logs (bf-580, bf-581) against the bound 4. `git diff --name-only --diff-filter=MDR 4aa600c^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**8 of 8 HOLD.**

## What it says, and what it does not
- Which of block 4's two address forms (`fr + (o + 0)`, `fr + o`) the stepper met is not measured here; both were in context.
- D6's stages 1–4a (typed, statics, env, transfer; in range over SrcUv; x86 over InstUv/X86Uv) are not done; nor is p1, the
  version theorem, m2, or any witness. 2 logs so far against D6's 5–11 and the row's 25–45.
