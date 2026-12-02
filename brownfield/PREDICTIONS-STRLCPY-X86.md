# PREDICTIONS — STATUS-vir row 585, stage 4: strlcpy's compiled run and its x86 run (crc32's InstCv and X86Cv, rows 575 and 580(b))

Written 2026-12-02 by the 130th vir head on local branch `brownfield-layer`. **Order, stated exactly:**
1. InstSv.lean and X86Sv.lean were DRAFTED in the working tree (uncommitted, unbuilt) while stage 3's first build queued.
2. This file was written after the drafts.
3. It is committed after stage 3 is green, BEFORE the drafts are committed and before any build of them.
So these rows were written by someone who had read the drafts. What they pin is the outcome of builds that have not run.

## The object (two files, crc32's InstCv and X86Cv re-aimed; hand-written, no spliced term)
- **Brownfield/S2B/InstSv.lean:** `strlcpy_cv_compiled` (namespace `Brownfield.S2BI`). It takes stage 2's `sv_compile_noovf` and
  discharges `hsrc` by stage 3's `sv_srcInRange_typed`, with Ls ≤ 2⁶⁰ and Ld ≤ 2⁶⁰ from `Placed`. It rewrites the result by
  stage 2's `sv_value_typed`.
- **Brownfield/S2B/X86Sv.lean:** `sv_noFaultP` (from stage 0b's SAFETY triple `strlcpy_cv_safe`, as cv_noFaultP from crc32's value
  triple) and `strlcpy_x86` (namespace `Brownfield.S2BX`). The latter is crc32_x86's composition (s2_init, S3.B.lift3u,
  S3.B.word_no_fault) with strlcpy's names. The x86 layout is renamed `Ly` and the cpu `cpu`, because strlcpy already uses `L`
  (the string length) and `s` (src's cap).

## Predictions
| id | prediction |
|---|---|
| SX1 | `strlcpy_cv_compiled` is GREEN on the three axioms. Its hypotheses are: the triple's value facts (hds, L's four facts); `inRange dsize`; the frame (σ, σf, hP, hd); and the loader's facts (WF, Placed, CellsInR, the two region lookups). **No `hLs : Ls < 2^63` is taken: Placed gives Ls ≤ 2⁶⁰.** |
| SX2 | `sv_noFaultP` is GREEN on the three axioms, from the safety triple. It needs hnul, not L's value facts, and it is cv_noFaultP's proof text with strlcpy's names. |
| SX3 | **`strlcpy_x86` is GREEN on the three axioms.** Every terminating source run of strlcpy's typed instance is matched by an x86 state R3-related to a word run that ends `done` with VRel-related `ofInt 64 L`, or by a resource exit. The layout hypotheses are parameters. **No lemma of S3 or of the thin chain is new:** the diff adds only InstSv and X86Sv. |
| SX4 | **Budget:** InstSv ≤ 45 lines and X86Sv ≤ 95; ≤ 3 builds at P2 on committed sources. |
| SX5 | **A pinned red** (attempts/, audit mode, one line): X86Sv with `h0`'s `envRel_cap2 hsR hdR` changed to `envRel_cap2 hdR hsR` (the two regions swapped against Γ₀'s order). Expected: ONE error, at that argument. It is an EnvRel for [cap d, cap s] where s2_init needs [cap s, cap d]. h0 keeps its stated type, so there are 0 errors elsewhere. |

**What would show this file wrong:** a premise of compile_x86_proved that strlcpy fails and crc32 met (a store-shaped x86 premise);
a lemma added outside InstSv/X86Sv; any axiom beyond the three; a row edited after the drafts are committed.
