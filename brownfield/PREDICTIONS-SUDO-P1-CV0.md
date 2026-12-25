# STATUS-vir row 705 stage 0a: p1's cap-var term — predictions, pinned BEFORE T is run and before any build

Written 2026-12-04 by the 167th vir head on local branch `brownfield-layer`. Row 705 takes p1 (sudo 1.9.5p1's packed unescape
loop, the VULNERABLE one; row 704 proved its value off the bug at L2) through the B chain that took D6 (p2) to x86 in row 586,
stage by stage, D6's files as the template (PRICE-SUDO-ITEM5-X86: 13–17 logs). Stage 0a is D6's stage 0a
(PREDICTIONS-SUDO-D6-CV0, RESULTS-SUDO-D6-CV0) for p1.

## What is run
- T, unchanged at this head:
  `python3 -I tools/llvm2s1.py object-SUDO/unescape_packed.O0.ll --layer --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_unesc_packed_mcv`.
- **`Brownfield/UnescD6P1CvProbe.lean`**, UnescD6CvProbe.lean's shape (namespace Brownfield.UP, `eUp size k := raiseT
  (tl_unesc_packed_mcv size k)`), at (size, k) = (4, 2).

## Derived before the pin
- From the intake (RESULTS-SUDO-D6-INTAKE DI3): T accepts p1 in these modes with 13 blocks, and the moving slots are from.addr
  and to.
- From p1's committed non-cap-var term TL_unesc_packed_mc.lean: 46 `.letOp`, with 14 `.load` and 8 `.store`. The same needles
  read D6's terms as 56 `.letOp` (mc and mcv) and 23 `.letE` (mcv), which are D6's pinned figures, so they serve as the control.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| PC1 | T rc 0. The ACCEPTED line names fn=unescape_packed, **13 blocks**, movechk=[from.addr, to]. The term's signature is `(ARG_size : Int) (ARG_k : Int)` (the two pointers become cap variables, as in D6's mcv). It has **46 `.letOp` and 22 `.letE`**: one letE per memory op, 14 loads + 8 stores. | T's output; the needles above over the file | any figure differs |
| PC2 | **UnescD6P1CvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders): `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true` at (4, 2), and the control `Tm.wfB 1` decides `false`. Each is on `[propext]` or fewer. | the bf log | a failure, or another axiom |
| PC3 | The probe is UnescD6CvProbe.lean with names changed only: `diff` shows the docstring, the import, the namespace pair, `eUp` for `eUv` and its body's term name, and the four theorem names in their checks and `#print` lines. **≤ 31 lines.** | `diff`, `wc -l` | any other line differs |
| PC4 | The term and the probe each build in under 60 s (D6's: 3.9 s and 1.2 s). | the log | over 60 s |

Builds: `PRIO=P2 ./logged-build.sh bf-400 Brownfield.UnescD6P1CvProbe` on committed sources (the emission and the probe are
committed before it). Next, stage 0b: the CV port of GreenUnescD6P1V (row 704) by tools/cv_port.py, predictions pinned first.
