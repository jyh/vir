# STATUS-vir row 517, stage A: one memory-free probe meets compile_x86's source side — predictions, pinned BEFORE any T change or proof

Written 2026-11-30 by the 113th vir head on local branch `brownfield-layer`, after RESULTS-KM3-T (row 515). **When this file is
committed, T is unchanged and no proof file for this row exists.** The writer is also the builder, so each row is a COUNT read
from build logs, tool output and git.

## What it is
Row 515 found that, for memory-free T output, the only source-side premise of `compile_x86` that fails is ⊢₂ (`hty`). It fails
because of the dispatcher's one default `app (int 0) (int 0)`. Stage A removes that default behind a flag, and then has the AGENT
write the lift with real annotations (the O111 shape: T emits S1, and an agent lifts S1 to L2, which the kernel checks). The first
probe is `u32_add` (`uint32_t u32_add(uint32_t a) { return a + 1u; }`, a flagless `add i32`).

Stage B is `compile_x86_proved` instantiated on the probe. It needs the s3 package in brownfield's lakefile. It is a later stage of
this row, predicted separately, and it is not in this file.

## The design (DEFAULTS)
- **T, `--no-default`:** the dispatcher's tag chain ends with the LAST block's body in place of the canonical fault. Every T-reachable
  tag is unchanged: tags are T's own constants, and the last tag's test was the only guard removed. The flag is OFF by default.
- **The lift is the agent's:** an L2 term `eU a` written by hand with ⊢₂ annotations. The kernel checks that it lowers EXACTLY to
  T's term, and that it is typed.
- **The spec** is C's: the answer is `bits 32` holding a + 1 mod 2^32 (`BitVec.ofInt 32 a + 1`), from `emp`.
- New proofs go in their own file, `Brownfield/TypedProbe.lean`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TP1 | With the flag OFF, T's output is byte-identical: the 9 TL_*.lean and the 3 int-mode T_*.lean regenerate cmp-EQUAL, and T's selftest reads 0 failed. | regenerate + `cmp`; `--selftest` | any byte differs, or any arm fails | blind |
| TP2 | With the flag ON, behaviour on reachable states is unchanged. `run_diff --layer` reads 400/400 on sum_copy and on each plant (with `--asan`), and `probe_layer` reads 0 disagree. | the tools' own lines | any disagree | blind |
| TP3 | **Red first, for TP2's instrument:** a T mutant that ends the chain with the FIRST block's body instead of the last reads DISAGREE on sum_copy, which has several tags. | `run_diff --mutant` | it reads 400/400 | blind |
| TP4 | The flag's u32_add term carries no constant-headed app: `constHeadApp (tl_u32_add_nd a) = false`, by `rfl`, for every a. | the build | it is true | blind |
| TP5 | The agent's lift `eU a`, checked by the kernel for every a: `lowerT (eU a) = tl_u32_add_nd a` (`rfl`), `HasType₂ [] [] (eU a) (bits 32)`, and `Fragment.ok (eU a) = true`; and `Tm.ok2 (eU a) = true` at in-range a. So all four source-side premises of `compile_x86` hold for a T-produced term. | the build | any one fails | blind |
| TP6 | `Triple emp (eU a) (fun v σ => v = .const (.bits .w32 (BitVec.ofInt 32 a + 1)) ∧ emp σ)`, kernel-checked, within the three. | the build | it does not close | blind |
| TP7 | Stage A closes in ≤ 8 bf builds, with a T diff of ≤ 15 changed lines (selftest arm excluded). | `saltbuild EXIT=` lines; `git diff --stat` | > 8 builds, or > 15 lines | blind |

**Scoring:** at TP5–TP6's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after
T's first change for this row, or after the first proof file, is committed.
