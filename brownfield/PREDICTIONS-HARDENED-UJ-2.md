# PREDICTIONS — STATUS-vir row 745, D6's stage 3: the HARDENED loop evaluates in range

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After RESULTS-HARDENED-UJ-0 (8/8) and -UJ-1 (5/5). Template: row 738's fixed-writer stage 3
(PREDICTIONS-HARDENED-FJ-5, 4/4). The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_d6_cvj_s3.py (committed with this pin) into scratch: renames printed; no plain name survives (asserted); its
self-check finds in SrcUj exactly the provenance line, the StepJ import and the 21 `vrunRSN` → `vrunRSNJ` lines (44 changed lines),
and in SrcTypedUj the provenance line alone. tools/open_census.py over the two dry files: 0 findings. `SRCUJ`, `SRUj`,
`unesc_cvj_srcInRange`, `uj_srcInRange_typed` occur 0 times in the tree. SrcUv is cut one block per declaration (`y3R` … `y18R`),
so each poison statement adds its three bindings (`.letE` ite, `.letE` ret, the probe `.load`) to ONE declaration: blocks 3–8's
and block 12's (RESULTS-HARDENED-UJ-0's census).

## The objects
`Brownfield/S2B/SrcUj.lean` and `SrcTypedUj.lean` by the tool from SrcUv and SrcTypedUv: renames (`SRCU` → `SRCUJ`, `UV` → `UJ`,
`Uv` → `Uj`, `uv` → `uj`, `unesc_cv_` → `unesc_cvj_`, `eTyU` → `eTyUj`, the stage-0 module and term), `import Brownfield.S2B.StepJ`,
and `vrunRSNJ` for `vrunRSN` (21).

## Predictions
| id | prediction |
|---|---|
| HU14 | The two committed files byte-equal to the dry run. |
| HU15 | SrcUj and SrcTypedUj GREEN at their FIRST build: `unesc_cvj_srcInRange` is the plain claim renamed (from's region length Lf ≤ 2⁶⁰, nothing else: no byte premise, as the in-range side needs no cell value), `uj_srcInRange_typed` likewise; 0 `sorry`; every printed axiom set within the three. Any error at that build is a heartbeat limit in one of the seven declarations whose block gained a statement (the named risk). |
| HU16 | **The red** (attempts/SrcUjMutL.lean, audit): `hLf` weakened to `Lf ≤ 2 ^ 63` in `unesc_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLf` (`y0R`'s argument); the site in the addendum. |
| HU17 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a poison statement `vrunRSNJ` cannot step (then a StepJ finding); a hypothesis beyond the plain claim's; an axiom beyond the
three; this file edited after the objects exist, except the addendum.
