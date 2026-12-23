# STATUS-vir row 517, stage B: the T-lifted probe through `compile_x86_proved` — predictions, pinned BEFORE the dependency or any proof

Written 2026-12-01 by the 113th vir head on local branch `brownfield-layer`, after RESULTS-TYPED-PROBE (stage A, TP1–TP7 HOLD). **When
this file is committed, brownfield's lakefile does not name s3, and no proof file for stage B exists.** The writer is also the
builder.

## What it is
Stage A gave `eU a`, the agent's typed lift of T's u32_add term, with all four source-side premises of `compile_x86` and a
`Triple` from `emp`. Stage B instantiates `S3.compile_x86_proved` (s3/S3/Proved.lean) on it. It is held to the router's standard,
k7/K7/RouterProved.lean's `router_triple_x86_proved_p`:
- every SOURCE and ENV premise is discharged;
- the TARGET-side premises stay hypotheses: the layout `C`/`P`, `ilen`, the code size, the buffer bounds, `L.Ok`, canonical
  addresses, the stub, the driver call, `rip` and liveness.

## The design (DEFAULTS)
- **The dependency:** `[[require]] s3` by path (`../s3`). lake-manifest.json is edited BY HAND, never by `lake update`. It adds s3
  (path), and the inherited bridge (path) and x86lean (git, s3's pinned rev 6f85116), with the entry shapes copied from
  s3/lake-manifest.json.
  - x86lean's package directory is an APFS clone of the main tree's s3/.lake/packages/x86lean, which holds the same rev.
  - s3's and bridge's build outputs are APFS clones of the main tree's. The sources are identical: `git diff --quiet HEAD
    brownfield-layer -- s3 bridge compiler l1 l2` reads rc 0.
- **The input store is `Store.empty`**, which is `emp`. Γ₀ = [], Δ₀ = [], vs = [] and ρw₀ = []. Every Layout and MemRel field is
  vacuous on it.
- **The theorem** (`u32_add_x86_proved`): for every finishing source run `Steps₂ (eU a, Store.empty) (.ret aR, σ')` whose `aR`
  evaluates to w, two things hold:
  - w is `bits 32` of a + 1, from stage A's `Triple`;
  - the machine reaches, after some mm steps, either DONE with the result VRel-related to w, or OVF, or RES. That is
    compile_x86_proved's clause (1).
- New code goes in its own file, `Brownfield/TypedProbeX86.lean`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TB1 | The dependency lands with no network fetch and no Mathlib or x86lean module rebuilt. The first stage-B build's log has no `git clone`, `fetch` or `Built Mathlib.`/`Built X86` lines. | that bf log, grepped for those needles beside a positive control (`Replayed`/`Built Brownfield.`) | any such line, or the build refused by saltbuild's no-mathlib check | blind |
| TB2 | `u32_add_x86_proved` is kernel-checked, within the three. Its only hypotheses are compile_x86_proved's target-side ones, a's range (`inRange a`), and the run. | the build log, and a read of the statement | it does not close, or it needs a source/env hypothesis kept | blind |
| TB3 | **Red first:** the same theorem with the answer stated as a + 2 fails at exactly one place, the answer's equation. Everything else elaborates. | the red build's log, its errors counted in both orders | any other error, or it proves | blind |
| TB4 | Stage B closes in ≤ 8 bf builds, counting the red. | `saltbuild EXIT=` lines | > 8 | blind |

**Scoring:** at TB2's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after the
lakefile change or the first proof file of stage B is committed.
