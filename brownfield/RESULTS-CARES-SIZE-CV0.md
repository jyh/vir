# RESULTS — STATUS-vir row 722 stage 0a: c-ares 1.12.0's size function's cap-var term (PREDICTIONS-CARES-SIZE-CV0, pinned at ca36adb)

Scored by the 168th vir head on local branch `brownfield-layer`. T's emission and the probe were committed at 4953f30, before their
first build. **4 of 4 HOLD.**

| id | verdict | receipt |
|---|---|---|
| CZ1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_cares_size_fixed_mcv` on object-CARES/cares_size_fixed.O0.ll). ACCEPTED fn=cares_size_fixed, **blocks=4**. The term has **no parameters** (`def tl_cares_size_fixed_mcv  : Code`), and its CAP-VAR header reads **Γ₀ = [CAP_name]**. It has **6 `.letOp` (5 `.m`, 1 `.load`), 1 `.letE` and 0 cap constants**, as derived. The file is 15 lines, sha256/16 be45918287146f4d, with 0 home paths. |
| CZ2 | **HOLDS** | bf-412 (module target Brownfield.CaresSizeCvProbe, P2) gave `saltbuild EXIT=0` at its FIRST build, with 0 errors in both orders. On `eZv`, `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 0` decides `false`. All four are on `[propext]`. |
| CZ3 | **HOLDS** | 28 lines (≤ 30). The `diff` against AdlerCvProbe.lean is 16 changed lines, all of them names: the header docstring's 3 lines and the control's one-line docstring ("name's" for "buf's"), the import, the namespace pair, `eZv`'s definition (no binders), the four theorems, and their four `#print` lines. |
| CZ4 | **HOLDS** | TL_cares_size_fixed_mcv built in 4.2 s and the probe in 1.1 s. The ticket waited about 9 minutes for the lock. |

## Reading
- The first c-ares function crosses T's `--cap-var` with no change to T: name's pointer is the one Γ₀ variable, and the term is
  closed (no scalar argument), so stage 0b's closed instance substitutes one cap into `eZv` and has no parameters to apply.
- **Next (stage 0b):** carry GreenCaresSizeV (row 709 S6a, namespace Brownfield.CZ, `cares_size_value`) onto the closed instance by
  tools/cv_port.py with a new one-cap wrapper (adler's mk_adler_cv.py is the model). Its predictions are pinned before its outputs
  are written.
