# RESULTS — STATUS-vir row 586 stage 0a: D6's cap-var term (PREDICTIONS-SUDO-D6-CV0, pinned at b1a676d)

Scored by the 131st vir head on local branch `brownfield-layer`. The emission and the probe were committed at b6d1aac, before their
first build.

| id | verdict | receipt |
|---|---|---|
| UC1 | **HOLDS** | T rc 0 (`--layer --no-default --movechk --cap-var --lean <absolute> --name tl_unesc_packed_fixed_mcv`). The ACCEPTED line names fn=unescape_packed, 19 blocks, movechk=[from.addr, to]. The written file's sha256 is 7945d197871ac4e02eb3aeec94e37f2620935bd46db53f902c002326880a048d, the pinned dry run's, so it is **byte-identical**. The header reads `Γ₀ = [CAP_from, CAP_user_args]`, and the def is `def tl_unesc_packed_fixed_mcv (ARG_size : Int) (ARG_k : Int) : Code`. Its size is 33,847 B against TL_unesc_packed_fixed_mc.lean's 33,145 B, so **1.021×**, within 1.10×. |
| UC2 | **HOLDS** | bf-271 (module target Brownfield.UnescD6CvProbe, P2) gave `saltbuild EXIT=0` at its FIRST build, with 0 errors in both orders and 0 lines containing `error`. At (size, k) = (4, 2), `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` decide `true`, and the control `Tm.wfB 1` decides `false`. Each of the four is on `[propext]`. |
| UC3 | **HOLDS** | 29 lines, against ≤ 30. `diff` against StrlcpyCvProbe.lean shows the docstring (2 lines → 3), the import, the namespace pair, `eUv (size k : Int)` for `eSv (dsize : Int)`, the instance `eUv 4 2` for `eSv 4` in all four checks, and the four theorem names in their `#print axioms` lines. Nothing else differs. The probe was written by a replacement script whose 14 replacements each had to hit its expected count, plus a residue check for strlcpy's names. |
| UC4 | **HOLDS** | From the log: TL_unesc_packed_fixed_mcv built in 3.9 s and the probe in 1.2 s, both under 60 s. strlcpy's took 4.7 s and 3.1 s. |

## Reading
- D6's cap-var term, under the flags its green triples were proved with, passes compile_x86's typing-free source tests. Both caps
  are Γ₀ variables: wfB 2 holds and wfB 1 fails.
- The pointer return `pair (bool true) o`, new against crc32 and strlcpy, passes ok2. That is what `Atom.ok2`'s `.const _ => true`
  arm says.
- **Next (stage 0b):** carry GreenUnescD6, GreenUnescD6V1 and GreenUnescD6V2 (namespace Brownfield.SD) onto the closed instance
  `eUv'`, as row 585 carried strlcpy's four files. Row 585's generator is generalized for this (tools/cv_port.py, with a wrapper
  per program). Its control is that strlcpy's config reproduces the four committed GreenStrlcpyCv files byte for byte. Stage 0b's
  own predictions are pinned before its outputs are written.
