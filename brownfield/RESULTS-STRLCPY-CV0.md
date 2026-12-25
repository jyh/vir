# RESULTS — STATUS-vir row 585 stage 0a: strlcpy's cap-var term (PREDICTIONS-STRLCPY-CV0, pinned at 4f1bc05)

Scored by the 129th vir head on local branch `brownfield-layer`. The emission and the probe were committed at 7a4110f, before their
first build.

| id | verdict | receipt |
|---|---|---|
| SV1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_strlcpy_mcv`). The header reads `Γ₀ = [CAP_src, CAP_dst]`, and `def tl_strlcpy_mcv (ARG_dsize : Int) : Code`. Its size is 22,070 B against TL_strlcpy_mc.lean's 21,558 B, so **1.024×**, within 1.10×. The dry run's 22,034 B differed only in the def names (`tProg` → `tl_strlcpy_mcv`). |
| SV2 | **HOLDS** | bf-255 (module target Brownfield.StrlcpyCvProbe), `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders. Both new modules were built (TL_strlcpy_mcv 4.7 s, the probe 3.1 s). At dsize = 4, `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 1` decides `false`. Each is on `[propext]`. |
| SV3 | **PART FALSE** | 28 lines, against ≤ 30. `diff` against X86Crc32CvProbe.lean shows names, the import, the instance (`eSv 4` for `eCv 0 1`) and the docstring, **plus one line the pin did not list: an added `#print axioms Brownfield.SV.fn_sv`**. crc32's probe printed three axioms lines, not four. It is a receipt line, not a change to a check, but it is a difference I did not predict. |

## Reading
- strlcpy's cap-var term, under the flags its green triples were proved with, passes compile_x86's typing-free source tests. Both
  caps are Γ₀ variables (wfB 2, and wfB 1 false).
- **Next (stage 0b):** re-prove GreenStrlcpy1/2 (the triple, in two stages) and GreenStrlcpyV1/V2 (the value) over `eSv`, closed
  by the two caps as crc32's `eCv'` was. GreenCrc32Cv did that with the SAME tactic text and a spliced entry (tools/splice_entry_cv.py,
  crc32-specific), in 2 builds (RESULTS-CRC32-CV). strlcpy has four files to carry, not two, and stores, which crc32 had none of.
  Its own predictions are pinned first.
- **Slip (disclosed in PREDICTIONS-STRLCPY-CV0):** the survey's dry run passed a relative `--lean` path and wrote a file into
  brownfield/. It was moved out, untracked, never committed.
