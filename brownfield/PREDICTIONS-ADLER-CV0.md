# PREDICTIONS — STATUS-vir row 588, stage 0a: adler32_z's CAP-VAR term (T's emission), in row 586 stage 0a's shape

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, BEFORE the emission is written into the tree and before
any build. SURVEY-ADLER-X86 is the price. Stage 0b (the green triple and value over this term) gets its own pin.

## The object
- **`Brownfield/TL_adler_cv.lean`**, written by
  `python3 -I tools/llvm2s1.py object-ADLER/adler32_z.O0.ll --layer --no-default --cap-var --lean <ABSOLUTE path> --name tl_adler_cv`.
  Its flags are TL_adler's (`--layer --no-default`, the term GreenAdler … GreenAdlerV4 are about) plus `--cap-var`.
- **`Brownfield/AdlerCvProbe.lean`**, UnescD6CvProbe's shape: `eAv adler len := raiseT (tl_adler_cv adler len)`, and at
  (adler, len) = (1, 4), by `decide +kernel`: `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` are true, and the control `Tm.wfB 0` is false.
  adler has ONE cap (buf), so the control is one slot short at 0.

**Measured before this pin** (a scratch script over T's `translate(…, layer, nodefault, capvar)`, writing nothing into the tree):
- With `--cap-var`: 210 letOp (175 `.m`, 35 load), 0 cap constants, 35 letE (one per load), Γ₀ = `[CAP_buf]`.
- Without it: the same 210 letOp, 1 cap constant, 0 letE. There are 31 blocks.
- The dry run's def is `def tl_adler_cv (ARG_adler : Int) (ARG_len : Int) : Code`. It is 45,607 B, sha256
  2d78831e1d213293e61bc0aa24784e4cc07d46b99df75d63c98d7140f1db86c7. TL_adler.lean is 44,591 B.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| AC1 | T exits 0 and writes TL_adler_cv.lean **byte-identical to the dry run** (the sha256 above). Its header names Γ₀ = [CAP_buf]. `tl_adler_cv` takes `(ARG_adler : Int) (ARG_len : Int)` only. Its size is within 1.10× of TL_adler.lean's. | T's rc; `shasum -a 256`; the header; `wc -c` |
| AC2 | **AdlerCvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders). wfB 1, fnOk and ok2 decide `true`, and the control wfB 0 decides `false`, each on `[propext]`. | EXIT; errors; axioms |
| AC3 | The probe is ≤ 30 lines. It differs from UnescD6CvProbe.lean only in names, the import, the instance (`eAv 1 4`), the Γ₀ slot counts (1 and the control's 0) and the docstring. | `wc -l`; `diff` read |
| AC4 | In the build log, TL_adler_cv and the probe each build in under 60 s. TL_unesc_packed_fixed_mcv took 3.9 s, and this term is 1.35× its size. | the log's per-module times |

## What would show this wrong
- **wfB 1 false:** buf's cap is not the Γ₀ variable at index 0.
- **wfB 0 true:** the control is vacuous.
- **fnOk false:** the dispatcher refers to Γ₀'s cap.
- **ok2 false:** an operand that S1/S2 refuse.
- **A non-identical emission:** T does not depend only on its input and flags.
