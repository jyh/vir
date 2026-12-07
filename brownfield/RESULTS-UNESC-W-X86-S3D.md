# RESULTS-UNESC-W-X86-S3D — STATUS-vir row 827, stage S3d: the W twin at stage 3 from its top; `uw_compile` with hsrc discharged

Scored 2026-12-06 by the 201st vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-X86-S3D (pin 95ce0a5f,
before bf-918; no addendum). **The helm's condition rides with every result (@130,049,419): under `--in-tag` the caller's pointer
array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's
caller.**

## Verdict: 5 of 5 HOLD; row 827 DONE
`Brownfield.S2BE.uw_compile` (S2B/SrcUwT.lean): S12's `uw_compile_noovf` with its open premise `hsrc` DISCHARGED. On every
well-formed, placed store with cells in range whose regions NewArgv, call, s1, s2 have lengths ≤ 2^60, every returning ⟶₂ run
of the W twin's typed instance is matched by a word run of its S1∘S2 compilation that ends `done`, with a `VRel`-related result.
No cell value, tag or room is assumed. Through `uw_srcInRange_typed` (the transfer) and `uw_srcInRange` (the top: one jump into
S3b's `uw_srcR`).

| id | verdict | evidence |
|---|---|---|
| S3D-1 | **HOLDS** | A fresh regeneration into scratch after both builds: SrcUwT.lean and attempts/SrcUwTRed.lean (`--red`), `cmp` 0 each. |
| S3D-2 | **HOLDS** | bf-918 (the red, built first) `attempts/SrcUwTRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders (`:L:C: error` 1, `^error:` 0), at **25:119**, "Application type mismatch" on the jump's second `rfl` (the state named with from's tag 1 against T's 0). |
| S3D-3 | **HOLDS** | bf-919 `Brownfield.S2B.SrcUwT`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, built in 1.0 s. 3 axiom lines, each `[propext, Classical.choice, Quot.sound]`: `uw_srcInRange`, `uw_srcInRange_typed`, `uw_compile`. No import clash between S3b's stack and S12's. |
| S3D-4 | **HOLDS** | 2 logs: bf-918, bf-919; inside the 1–2 estimate. |
| S3D-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 95ce0a5f^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 4 added files), measured before this file's commit. |

## Row 827, whole (PLAN-UNESC-W-X86-S3 §4: 6–13 logs estimated)
S3b0 5 logs (bf-909..913), S3b 4 (bf-914..917), S3d 2 (bf-918, bf-919): **11 logs**, inside the estimate. One disclosed budget
(S3b's w22R at 400,000, measured 354,270).

## Limits
- Partial correctness of the compilation, at stage 3's range facts; the x86 headline (G_mem and the read-back of call) is row
  828's (X1/X2).
- `uw_compile`'s store hypotheses (`σ.WF`, `Placed σ`, `CellsInR σ`) are S12's loader's, unchanged.
