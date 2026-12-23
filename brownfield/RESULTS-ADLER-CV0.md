# RESULTS — STATUS-vir row 588 stage 0a: adler32_z's cap-var term (PREDICTIONS-ADLER-CV0)

Scored by the 131st vir head on local branch `brownfield-layer`. The emission and the probe were committed at 7d47765, before their
first build.

| id | verdict | receipt |
|---|---|---|
| AC1 | **HOLDS** | T rc 0 (`--layer --no-default --cap-var --lean <absolute> --name tl_adler_cv`; ACCEPTED, 31 blocks). The written file's sha256 is 2d78831e1d213293e61bc0aa24784e4cc07d46b99df75d63c98d7140f1db86c7, the pinned dry run's, so it is **byte-identical**. Γ₀ = [CAP_buf]. `def tl_adler_cv (ARG_adler : Int) (ARG_len : Int) : Code`. 45,607 B against TL_adler.lean's 44,591 B: **1.023×**. |
| AC2 | **HOLDS** | bf-282 (P2) gave `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders. At (adler, len) = (1, 4): `Tm.wfB 1`, `Tm.fnOk` and `Tm.ok2` are `true`, and the control `Tm.wfB 0` is `false`. Each is on `[propext]`. |
| AC3 | **HOLDS** | 28 lines (≤ 30). The probe differs from UnescD6CvProbe.lean in names, the import, the instance (`eAv 1 4`), the Γ₀ slot counts (wfB 1, and the control's 0) and the docstring. Two docstring lines were corrected by hand for the one-cap case after the replacement script. |
| AC4 | **HOLDS** | TL_adler_cv 2.8 s and the probe 1.4 s, both under 60 s. |

## Next (stage 0b)
Carry GreenAdler … GreenAdlerV4 (`adler_safe`, `adler_value`) onto the closed instance through tools/cv_port.py with an adler config.
The closed instance has ONE cap (one `.subst`). SURVEY-ADLER-X86 names the risk: each DO16 trip lemma gains 16 inserted letE steps
under a per-declaration budget. Its own predictions are pinned first.
