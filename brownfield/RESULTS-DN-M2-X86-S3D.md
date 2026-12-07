# RESULTS-DN-M2-X86-S3D — STATUS-vir row 874, stage S3d: M2's term at stage 3 from its top, and hsrc discharged (scored against pin 2970f0a0)

Scored 2026-12-07 by the 235th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-M2-X86-S3D (pinned at
2970f0a0 before bf-1034; no addendum). **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within
its length.**

## Verdict: 5 of 5 HOLD; row 874's stage 3 DONE
`Brownfield.S2BE.dnM2_compile` (S2B/SrcDnM2T.lean): the agent-written musl fix M2's S2B instance, compiled by S1∘S2 against
the scaled loader's layout and memory, on every well-formed placed store with cells in range, the two lookups, and DnClaim's
`B1 Lbase en src` and `MsgLen en`: every returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with
a `VRel`-related result. Its source-range premise `hsrc` is DISCHARGED by `dnM2_srcInRange_typed` (S3b's `dnM2_srcR` through
the closed instance's top and S12's transfer). Each of the three is `[propext, Classical.choice, Quot.sound]`.

| id | verdict | evidence |
|---|---|---|
| M3D-1 | **HOLDS** | A fresh regeneration into scratch after both builds: SrcDnM2T.lean and attempts/SrcDnM2TRed.lean (`--red`, which printed `RED-SITE 30:23` again), `cmp` 0 each. |
| M3D-2 | **HOLDS** | bf-1034 (the red, built first) `attempts/SrcDnM2TRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders (`:L:C: error` 1, `^error:` 0), at **30:23**, "Application type mismatch" on the jump's second `rfl`: expected `Atom.eval (DNV.One.sDn1 0 (BitVec.ofInt 32 space) (1#32) (0#32) (0#32) (0#32) 0 0 0 0 base dest en src) = some …`. Nothing before it errs. |
| M3D-3 | **HOLDS** | bf-1035 `Brownfield.S2B.SrcDnM2T`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings in SrcDnM2T.lean. 3 axiom lines (SrcDnM2T.lean:69–71), each `[propext, Classical.choice, Quot.sound]`: `dnM2_srcInRange`, `dnM2_srcInRange_typed`, `dnM2_compile`. No import clash between S3b's stack and S12's with GreenDnM2H2. |
| M3D-4 | **HOLDS** | 2 logs: bf-1034, bf-1035. |
| M3D-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 2970f0a0^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 4 added files), measured before this file's commit. |

## Row 874's stage 3, whole (PRICE-MUSL-M2-X86-S3: 5–8 logs)
6 logs: the probe bf-1030 (RESULTS-DN-M2-X86-S3P 8/8), S3b bf-1031–1033 (RESULTS-DN-M2-X86-S3B 6/7, M3B-2p PART FALSE in its
budget clause), S3d bf-1034–1035 (5/5). The one part that was not a re-aim of v1.1.2's stage 3, the outer loop without a
counter, closed by the re-price's lexicographic measure at its first build.

## Limits
- Stage 3 and the compile theorem at L2/S2B level; the x86 statements are row 875 (X1/X2: `dnM2_x86j_value`, `dnM2_x86j_out`).
- The hypotheses are the store's own facts and DnClaim's B1 and MsgLen; ASSUMED (B1) rides with every result.
