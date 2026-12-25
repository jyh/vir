# RESULTS — STATUS-vir row 600 stage 0a: m2's cap-var term (PREDICTIONS-M2-CV0, pinned at 9974642)

Scored by the 135th vir head on local branch `brownfield-layer`. The emission and the probe were committed at c1eed5a, before their
first build. The chain is arm (S), safety only (SURVEY-S2B-FIFTH Addendum 1).

| id | verdict | receipt |
|---|---|---|
| M1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_unesc_m2_mcv`). The written file's sha256 is f380d07b2698e00c8b225995266fa8cbf9a632b72f9a4ff6ff7c513d52bbcc20, 15,550 B: the dry run's, byte for byte. Its header reads Γ₀ = [CAP_from, CAP_user_args]; its def is `tl_unesc_m2_mcv (ARG_size : Int)`. |
| M2 | **HOLDS** | bf-322 (module target Brownfield.UnescM2CvProbe, `ticket P2`) gave `saltbuild EXIT=0` at its FIRST build: 0 errors in both orders, 0 lines containing `error`, 0 `sorry`. At size = 4, `wf_mv` (wfB 2), `fn_mv` and `ok2_mv` decide `true`, and the control `wf_mv_short` (wfB 1) decides `false`. All four print `[propext]`. |
| M3 | **HOLDS** | 29 lines, against ≤ 30. `diff` against UnescD6CvProbe.lean shows only the docstring (3 lines), the import, the namespace pair (`MV` for `UV`), `eMv (size : Int)` for `eUv (size k : Int)`, the instance `eMv 4` for `eUv 4 2`, and the renamed theorems and their `#print axioms` lines. |
| M4 | **HOLDS** | From the log: TL_unesc_m2_mcv built in 3.4 s and the probe in 1.2 s, both under 60 s (D6's: 3.9 s and 1.2 s). |

## Reading
- m2's cap-var term, under the flags `unesc_m2_safe` was proved with, passes compile_x86's typing-free source tests. Both caps are Γ₀
  variables: wfB 2 holds and wfB 1 fails.
- **Next (stage 0b):** carry GreenUnesc2 (namespace Brownfield.SM; `unesc_m2_safe` and its block lemmas) onto the closed instance,
  by tools/cv_port.py with a wrapper for m2 (D6's shape, tools/mk_unesc_d6_cv.py). Safety only: no value file is carried. Stage 0b's
  own predictions are pinned before its outputs are written.
