# evidence's READ-518 F1: is any other name in the library auto-bound? — predictions, pinned BEFORE the build

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer` (head dbda521), taking evidence's F1 LOW
(the bf-060 statement audit covered 21 theorems; 89 are named in RESULTS; 40 of 42 library files lack `autoImplicit false`)
and its remedy: `autoImplicit = false` in the `Brownfield` lean_lib's `leanOptions`. **When this file is committed, the
lakefile is unchanged and no build of it exists.** The writer is also the builder.

## The census, and why it takes two builds
- **Build A:** the lakefile gains `leanOptions = { autoImplicit = false }` on `[[lean_lib]] Brownfield`; no source file
  changes; the targets are all 42 modules under `Brownfield/` (the library root imports only 13). Its positive control is
  the known auto-bound `emp` at TypedProbe.lean:77.
- **A red module hides its dependents:** Lake builds nothing that imports a failed module. TypedProbe's three dependents
  (TypedProbeX86, TypedLand, X86Live) are therefore unchecked by A, so A alone is NOT the census evidence proposed.
- **Build B:** one line, `set_option autoImplicit true in`, directly before `theorem eU_triple` (TypedProbe.lean:76). It is
  a declared exemption: the statement stays exactly as recorded (RESULTS-TYPED-PROBE Add. 2: `∀ {emp : Assn}`) and every
  later file that cites it is unchanged. Targets are the same 42.
- **Out of scope, declared:** files under `attempts/` (audit files run by `lake env lean`, which do not take the lib's
  `leanOptions`), and the imported packages (compiler, l1, l2, s3, bridge, x86lean), which are never edited here.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| AI1 | Build A: EXIT=1. Every error is in TypedProbe.lean; the first is at line 77 (`emp` unknown). 38 other modules build; TypedProbeX86, TypedLand and X86Live are not built. | the bf log; errors counted in both orders, with plain `grep -c` beside | an error in any file other than TypedProbe.lean, no error at :77, or a dependent built | blind |
| AI2 | Build B: EXIT=0, all 42 modules built or replayed, 0 errors. So no name in the library is auto-bound except the one exempted. | the bf log | any error, or a module not built | blind |
| AI3 | The census takes exactly 2 bf builds. | `saltbuild EXIT=` lines | more than 2 | blind |

**What would show this file wrong:** a row edited after the lakefile change is committed.
