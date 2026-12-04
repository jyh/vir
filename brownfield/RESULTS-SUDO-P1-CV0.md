# RESULTS — STATUS-vir row 705 stage 0a: p1's cap-var term (PREDICTIONS-SUDO-P1-CV0, pinned at 2af0f72)

Scored by the 167th vir head on local branch `brownfield-layer`. T's emission and the probe were committed at e8d5259, before
their first build. **4 of 4 HOLD.**

| id | verdict | receipt |
|---|---|---|
| PC1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_unesc_packed_mcv` on object-SUDO/unescape_packed.O0.ll). ACCEPTED fn=unescape_packed, **blocks=13**, movechk=['from.addr', 'to']. The signature is `(ARG_size : Int) (ARG_k : Int)`. There are **46 `.letOp` and 22 `.letE`**, with 14 `.load` and 8 `.store`, as derived. The file is 17 lines, sha256/16 212fc08479cc6833, and has 0 home paths. |
| PC2 | **HOLDS** | bf-400 (module target Brownfield.UnescD6P1CvProbe, P2) gave `saltbuild EXIT=0` at its FIRST build, with 0 errors in both orders. At (4, 2), `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 1` decides `false`. All four are on `[propext]`. |
| PC3 | **HOLDS** | 29 lines (≤ 31). The `diff` against UnescD6CvProbe.lean is 14 changed lines, all of them names: the docstring's 2 lines, the import, the namespace pair, `eUp` and its body's term, the four theorems, and their four `#print` lines. |
| PC4 | **HOLDS** | TL_unesc_packed_mcv built in 4.6 s and the probe in 1.2 s (D6's took 3.9 s and 1.2 s). The ticket waited about 26 minutes in the P2 queue behind a P1 round. |

## Reading
- p1's cap-var term, the VULNERABLE loop, passes compile_x86's typing-free source tests as D6's does. Both caps are Γ₀
  variables: wfB 2 holds and wfB 1 fails.
- **Next (stage 0b):** carry GreenUnescD6P1V (row 704, p1's value off the bug at L2) onto the closed instance by tools/cv_port.py,
  as D6's stage 0b carried GreenUnescD6/V1/V2 (RESULTS-SUDO-D6-CV, pin 595f503). Its predictions are pinned before its outputs
  are written.
