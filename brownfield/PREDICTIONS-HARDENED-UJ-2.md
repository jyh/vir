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

## ADDENDUM 1 — the first build is RED at the named risk; the measurement; the repair (2026-12-05 15:39 PST, before the repair build)
- **bf-584** (the first build, targets SrcUj + SrcTypedUj): `saltbuild EXIT=1`, 4 errors (all in the `error: <file>:<l>:<c>:`
  order; 0 in the other): **`y12R` timed out at 200000 heartbeats** (:103:0 `whnf`; :109:8 `jR`'s default `hA` not synthesized,
  the same timeout), and `y10R` reports `unknown constant y12R` (:112:8, it applies `y12R`). Every other declaration built:
  y18R, y17R, y3B and the rest printed their axiom sets. **HU15's first sentence is FALSE as worded; its second (an error is a
  heartbeat limit in a declaration whose block gained a statement) HOLDS.** Block 12 is the one block holding a poison statement
  in EACH arm of its `o + 1 = 0` test. The log carried one LEAN_PATH home path, redacted by `sed` before any commit.
- **bf-585** (a MEASUREMENT, attempts/SrcUjHB12.lean, audit): SrcUj with `Elab.async false` and `y12R` alone under
  `#count_heartbeats in set_option maxHeartbeats 3000000 in`: `saltbuild EXIT=0`, **`y12R` used 214,199 heartbeats** (elaboration
  and the kernel's check; 7 % over 200000); Lean's suggestion at that reading: `set_option maxHeartbeats 400000 in`.
- **The repair (a design fork, decided by the measurement):** (A) a DISCLOSED `set_option maxHeartbeats 400000 in` on `y12R` alone,
  at its measured need; (B) split `y12R` (a seat card), a block surgery that p1's block 9 and m2's block 8,
  the same two-arm shape, would need again. **(A) is taken**: tools/mk_unesc_d6_cvj_s3.py gains that one edit (anchor count 1)
  and its docstring says so; the regenerated SrcUj differs from the committed one by exactly two added lines (a comment naming the
  reading, and the `set_option`); SrcTypedUj is unchanged. Wrong if the repaired build times out anywhere or any other
  declaration needs a budget. The red (HU16) and its site follow in ADDENDUM 2, after the repaired build.

## ADDENDUM 2 — the repaired build, the red's site (2026-12-05 15:41 PST, before the red is built)
- **bf-586** (targets SrcUj + SrcTypedUj, the repair of ADDENDUM 1): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`;
  SrcUj 60 s, SrcTypedUj 0.9 s; `y18R`, `y17R`, `y12R`, `y3B`, `y3R`, `y1R`, `unesc_cvj_srcInRange` and `uj_srcInRange_typed` on
  [propext, Classical.choice, Quot.sound]. No other declaration needed a budget.
- **The red** attempts/SrcUjMutL.lean: line 259 with `2 ^ 60` → `2 ^ 63` (`diff`: that line only). **HU16's site: :263:32**, the
  `hLf` argument of `y0R` in the claim's proof, by the rule FJ-5's red measured (bf-518 at :454:34: column 34 of its line 454 is
  `hLn`, re-derived from its file), derived by codepoint column from the red file. No prediction moves.
