# PREDICTIONS — STATUS-vir row 585, stage 0a: strlcpy's CAP-VAR term (T's emission), in the shape of row 564's TC5

Pinned 2026-12-02 by the 129th vir head on local branch `brownfield-layer`, BEFORE the emission is written into the tree and before
any build. SURVEY-S2B-NEXT picked strlcpy as the next program through the x86 edge. Stage 0b (the green triple and value over this
term) gets its own pin.

## The object
- **`Brownfield/TL_strlcpy_mcv.lean`**, written by
  `python3 -I tools/llvm2s1.py object-STRLCPY/strlcpy.O0.ll --layer --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_strlcpy_mcv`.
  Its flags are TL_strlcpy_mc's (RESULTS-STRLCPY-TRIPLE-2: `--layer --no-default --movechk`, the term the green triples are
  about) plus `--cap-var`.
- **`Brownfield/StrlcpyCvProbe.lean`**, a copy of X86Crc32CvProbe.lean's shape: `eSv dsize := raiseT (tl_strlcpy_mcv dsize)`, and
  at dsize = 4, by `decide +kernel`: `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` are true, and the control `Tm.wfB 1` is false.

**Measured before this pin.**
- T's term under these flags (a scratch script over `translate(…, layer, nodefault, movechk, capvar)`) has 39 letOp: 26 `.m`,
  8 load, 5 store, and 0 cap constants. Without `--cap-var` it has the same 39 and 2 cap constants.
- A scratch dry run printed the header `Γ₀ = [CAP_src, CAP_dst] (index 0 first)` and a def taking `(ARG_dsize : Int)` only.
  Its size was 22,034 B, against TL_strlcpy_mc.lean's 21,558 B.
- (That dry run's `--lean` argument was relative and wrote a file into brownfield/. It was moved out of the tree, untracked and never
  committed. Hence the ABSOLUTE path above.)

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SV1 | T exits 0 and writes TL_strlcpy_mcv.lean. Its header names Γ₀ = [CAP_src, CAP_dst], and `tl_strlcpy_mcv` takes `(ARG_dsize : Int)` only. Its size is within 1.10× of TL_strlcpy_mc.lean's. | T's rc; the header; `wc -c` |
| SV2 | **StrlcpyCvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders): wfB 2, fnOk and ok2 decide `true`, and the control wfB 1 decides `false`. The axioms of each are within `[propext, Classical.choice, Quot.sound]`. | EXIT; errors; axioms |
| SV3 | The probe is ≤ 30 lines, and differs from X86Crc32CvProbe.lean only in names, the import, the instance (`dsize = 4` for `(0, 1)`) and the docstring. | `wc -l`; `diff` read |

## What would show this wrong
- **wfB 2 false:** a cap is not a Γ₀ variable at the expected index.
- **ok2 false:** an operand shape that S1/S2 refuse. Stage 0b would then have nothing to carry to x86.
