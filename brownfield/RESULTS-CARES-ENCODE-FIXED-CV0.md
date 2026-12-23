# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 0a: c-ares 1.12.0's writer's cap-var term (PREDICTIONS-CARES-ENCODE-FIXED-CV0, pinned at 095ad88)

Scored by the 170th vir head on local branch `brownfield-layer`. T's emission and the probe were committed at 19ce984, before their
first build. **4 of 4 HOLD.**

| id | verdict | receipt |
|---|---|---|
| FC1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_cares_encode_fixed_mcv` on object-CARES/cares_encode_fixed.O0.ll). ACCEPTED fn=cares_encode_fixed, **blocks=33**, movechk=['name.addr', 'p', 'q']. The term has **no parameters** (`def tl_cares_encode_fixed_mcv  : Code`), and its CAP-VAR header reads **Γ₀ = [CAP_name, CAP_q0]**, the order derived from T's reverse first-seen rule. Needles over the file: `.letOp` 78, `.letOp (.m` 49, `.letOp .load` 23, `.letOp .store` 6, `.letE` 29, `.const (.cap` 0. |
| FC2 | **HOLDS** | bf-432 (module target Brownfield.CaresEncodeFixedCvProbe, P2) gave `saltbuild EXIT=0` at its FIRST build, with 0 errors in both orders. On `eFv`, `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 1` decides `false`. All four are on `[propext]`. |
| FC3 | **HOLDS** | 28 lines (≤ 30). The `diff` against CaresCountCvProbe.lean is 32 changed lines (16 on each side) of the allowed kinds: the header docstring (3 lines: the stage, Γ₀ and the wfB levels), the import, the namespace pair, `eFv`'s definition, the four theorems (names and wfB levels) and their four `#print` lines. **Disclosed:** one of them is the control theorem's own docstring (`one Γ₀ slot`, `the outer cap`), which the pin's list counts under "the four theorems" only by reading. |
| FC4 | **HOLDS** | TL_cares_encode_fixed_mcv built in 2.9 s and the probe in 1.3 s. |

## Reading
- The third c-ares function, and the first with TWO pointer arguments in this row, crosses T's `--cap-var` with no change to T.
  Both pointers become Γ₀ variables (no parameters remain), and each of the 29 memory ops takes its cap from a letE (29 = 23 + 6).
- T's ACCEPTED line also lists `undef_passed` for `len`, `p` and `retval` at two blocks (`if.end`, `land.lhs.true`). It is
  recorded here, unread, for stage 3, which reads each block's state.
- **Next (stage 0b):** carry the L2 files (GreenCaresSafe's `cares_fixed_safe` and GreenCaresVT's `cares_fixed_value_tight`,
  namespace Brownfield.CS) onto the closed instance by tools/cv_port.py with a two-cap wrapper. Its predictions are pinned before
  its output is written.
