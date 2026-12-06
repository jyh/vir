# PREDICTIONS — STATUS-vir row 780 (third program): strlcpy's native census and its x86-64 TEST ORACLE

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/strlcpy_oracle_x86.py has built or run
anything. No Lean. PRICE-ORACLE-X86's arm O1 for `strlcpy_x86j` (S2B/X86Svj.lean) and `strlcpy_x86j_of_gen`
(S2B/X86GenCSj.lean): both over `eTySj dsize`, both concluding with the return `L`, the index of src's first NUL. strlcpy had no
native census; this tool adds a harness (controls/strlcpy-native/main_strlcpy.c, committed with this pin).

## Measured before the pin (not predictions; Python only, a scratch script loading the pinned tool)
- **The TIE** (textual): the conclusion `valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)` once in each file; the NUL
  premises `(hLz : …) (hLn : NoZ s fs L)` once in X86Svj.lean.
- **The census:** 1,008 cases (L 0..20 × four NUL-free patterns × two source tails × six dsize values, Ld = dsize exactly);
  0 outside the theorems' domain.
- The spec mutant (a return truncated to min(L, dsize)) separates **344** cases from the proved L.

## The object
tools/strlcpy_oracle_x86.py and controls/strlcpy-native/main_strlcpy.c (both committed with this pin): three builds with ASan
of the harness + object-STRLCPY/strlcpy.c: N arm64 -O0 -g, A `-arch x86_64` -O0 -g, B `-arch x86_64` -O2 -g. ONE run, its output
in logs/oracle-strlcpy-x86.out.

## Predictions
| id | prediction |
|---|---|
| OL0 | The tool's TIE line reads 1, 1 and 1; census 1,008, 0 domain violations. |
| OL1 | All three builds rc 0; `file`: arm64 for N, x86_64 for A and B. |
| OL2 | At N, A and B: **1008 of 1008** cases return the proved L; ASan reports 0 (dst is touched only within dsize = Ld; a 0-size dst is no block at all); rc 0. |
| OL3 | The spec mutant differs from each build's run on **344 of 1008** (it follows from OL2). |
| OL4 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` lists 0; with `A`, the control). |

## What would show this file wrong
any OL line other than predicted; this file edited after the run, except a dated addendum.
