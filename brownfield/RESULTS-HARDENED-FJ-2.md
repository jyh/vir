# RESULTS — STATUS-vir row 738, the fixed writer's stage 0d: V2, the VALUE claim, over the HARDENED term (pinned 2748080)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (2748080); the object, committed
before its build (2202315); bf-511 (green); ADDENDUM 1 and the red (07e4982); bf-512 (the red).

**c-ares 1.12.0's writer, translated with unwritten reads FAULTING, has its VALUE at L2.** `FJ.cares_fixed_cvj_value` is the plain
`cares_fixed_cv_value` (CX1: the run returns retC (enc s) and leaves q0 holding (enc s).1) plus ONE premise, `hbyte`. With
RESULTS-HARDENED-FJ-0 (safety) the hardened writer now has both of row 722's L2 claims for the plain one.

| id | measured | verdict |
|---|---|---|
| HH1 | Byte-equal to the dry run (`cmp` 0); bf-511, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `o4V` and `cares_fixed_cvj_value` on [propext, Classical.choice, Quot.sound]; the claim differs from the plain one by exactly the `hbyte` binder (`diff`). | **HOLDS** |
| HH2 | `letIteT` appears 0 times in the file. | **HOLDS** |
| HH3 | bf-512 (audit, o4V's `hbp''` deleted): `saltbuild EXIT=1`, **ONE error, at :156:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HH4 | 2 logs (bf-511, bf-512) against the bound 3. `git diff --name-only --diff-filter=MDR 2748080^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## Where the fixed writer stands (row 738)
Stages 0a–0d DONE in 6 logs (bf-507..512): safety (FJ-0), V1 (FJ-1), V2 with the value claim (FJ-2); every object green at its first
build, every red at its placed site. Left: VT (351 lines, 22 `vrunV`: `cares_fixed_cv_value_tight`, which TransferFv also carries),
then stages 1–4a by the count's tools; then the 1.11.0 writer (its V1, V2, VT and GreenCaresEncCv). 6 logs of 23–41 spent.
