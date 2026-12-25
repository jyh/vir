# RESULTS — STATUS-vir row 722 cares_count stage 0a: c-ares 1.11.0's count function's cap-var term (PREDICTIONS-CARES-COUNT-CV0, pinned at b96f8bc)

Scored by the 169th vir head on local branch `brownfield-layer`. T's emission and the probe were committed at d94d9ef, before their
first build. **4 of 4 HOLD.**

| id | verdict | receipt |
|---|---|---|
| KC1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_cares_count_mcv` on object-CARES/cares_count.O0.ll). ACCEPTED fn=cares_count, **blocks=11**, movechk=['p']. The term has **no parameters** (`def tl_cares_count_mcv  : Code`), and its CAP-VAR header reads **Γ₀ = [CAP_name]**. Needles over the file: `.letOp` 23, `.letOp (.m` 16, `.letOp .load` 7, `.letOp .store` 0, `.letE` 7, `.const (.cap` 0. |
| KC2 | **HOLDS** | bf-422 (module target Brownfield.CaresCountCvProbe, P2) gave `saltbuild EXIT=0` at its FIRST build, with 0 errors in both orders. On `eKv`, `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 0` decides `false`. All four are on `[propext]`. |
| KC3 | **HOLDS** | 28 lines (≤ 30). The `diff` against CaresSizeCvProbe.lean is 13 changed lines, all of the allowed kinds: the header docstring's first line, the import, the namespace pair, `eKv`'s definition, the four theorems and their four `#print` lines. |
| KC4 | **HOLDS** | TL_cares_count_mcv built in 1.0 s and the probe in 0.96 s. The ticket did not queue. |

## Reading
- The second c-ares function crosses T's `--cap-var` with no change to T, as the first did: name's pointer is the one Γ₀ variable;
  the moving pointer p is a state slot (movechk), so its loads take their cap from the state through one letE each (7 = 7).
- **Next (stage 0b):** carry GreenCaresCountV (row 709, namespace Brownfield.CK) onto the closed instance by tools/cv_port.py with a
  new one-cap wrapper (tools/mk_cares_size_cv.py is the model: it already handles a parameterless term and a mid-body `open`).
  Its predictions are pinned before its output is written.
