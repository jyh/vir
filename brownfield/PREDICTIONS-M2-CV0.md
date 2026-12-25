# PREDICTIONS — STATUS-vir row 600, stage 0a: m2's CAP-VAR term (T's emission), in the shape of D6's stage 0a (PREDICTIONS-SUDO-D6-CV0)

Pinned 2026-12-02 by the 135th vir head on local branch `brownfield-layer`, BEFORE the emission is written into the tree and before
any build. m2 is sudo's fixed `unescape_one` loop with its two room checks removed (row 543); its chain is arm (S), safety only
(SURVEY-S2B-FIFTH Addendum 1). Stage 0b (the green triple over this term) gets its own pin.

## The object
- **`Brownfield/TL_unesc_m2_mcv.lean`**, written by
  `python3 -I tools/llvm2s1.py object-SUDO/unescape_one_m2.O0.ll --layer --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_unesc_m2_mcv`.
  Its flags are TL_unesc_m2_mc's (`--layer --no-default --movechk`, the term `unesc_m2_safe` is about) plus `--cap-var`. T is
  unchanged at this head.
- **`Brownfield/UnescM2CvProbe.lean`**, UnescD6CvProbe.lean's shape: `eMv size := raiseT (tl_unesc_m2_mcv size)`, and at size = 4,
  by `decide +kernel`: `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` are true, and the control `Tm.wfB 1` is false. m2 never reads size, so any
  numeral closes the term; 4 is D6's.

**Measured before this pin** (a dry run of T's CLI into a scratch path; nothing written into the tree):
- T printed `ACCEPTED object-SUDO/unescape_one_m2.O0.ll: fn=unescape_one blocks=10 …`.
- The dry run is 15,550 B, sha256 f380d07b2698e00c8b225995266fa8cbf9a632b72f9a4ff6ff7c513d52bbcc20. TL_unesc_m2_mc.lean is
  14,804 B.
- Its header reads `Γ₀ = [CAP_from, CAP_user_args] (index 0 first)`, and its def is `def tl_unesc_m2_mcv (ARG_size : Int) : Code`.
- Its body (lines 11 on) has 49 `.letOp` (24 `.m`, 15 `.load`, 10 `.store`), 0 `.cap ` constants and 25 `.letE`. TL_unesc_m2_mc
  has the same 49 `.letOp`, 2 `.cap ` constants and 0 `.letE`.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| M1 | T exits 0 and writes TL_unesc_m2_mcv.lean **byte-identical to the dry run** (the sha256 above). Its header names Γ₀ = [CAP_from, CAP_user_args]; `tl_unesc_m2_mcv` takes `(ARG_size : Int)`. | `shasum -a 256`; `grep` |
| M2 | **UnescM2CvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders). wfB 2, fnOk and ok2 decide `true`, and the control wfB 1 decides `false`. Each prints `[propext]` at most. | the log's EXIT line, error counts in both orders, the four axioms lines |
| M3 | The probe is ≤ 30 lines. It differs from UnescD6CvProbe.lean only in names, the import, the instance (`eMv 4` for `eUv 4 2`, one parameter) and the docstring. | `wc -l`; `diff` read |
| M4 | In the build log, TL_unesc_m2_mcv and the probe each build in under 60 s. D6's took 3.9 s and 1.2 s, and this term is 0.46× D6's bytes (15,550 / 33,847). | the log's per-module times |

## What would show this wrong
- **wfB 2 false:** a cap is not a Γ₀ variable at the expected index.
- **wfB 1 true:** the control is vacuous, and the wfB 2 green says nothing about the caps.
- **fnOk false:** the dispatcher refers to a Γ₀ cap under a binder, which the cap-var route cannot carry.
- **ok2 false:** an operand shape S1/S2 refuse, so stage 0b would have nothing to carry to x86.
- **A non-identical emission (M1):** T does not depend only on its input and flags, or a later edit reached T.
