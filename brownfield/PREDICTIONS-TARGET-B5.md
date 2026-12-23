# STATUS-vir row 521, step 3c: the free-a byte count by REDUCTION, then the every-a theorem — predictions, pinned BEFORE the build

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`, after bf-071 (PREDICTIONS-TARGET-B4):
- FP5 HOLDS: at a free a, `#reduce` gives 94 numeral sizes, the same list as at a = 5, with sum `fun a => 1274`;
- FP6 FALSIFIED: `with_unfolding_all rfl` timed out at the bound.
So nothing inspects `a`. Reduction computes the count in seconds, and the elaborator's DEFINITIONAL-EQUALITY check against the
literal does not finish, at either transparency. This step uses reduction, the engine that works: `conv_lhs => reduce` rewrites
the left side to its normal form, and the kernel checks the result. **When this file is committed, the build file does not exist.**
The writer is also the builder.

## The build (one audit build of attempts/ConcreteEveryA2.lean, importing Brownfield.X86Concrete; maxRecDepth 200000, heartbeats BOUNDED at 4,000,000)
- `bytes_u_red (a : Int) : S3.bytes (Cu a) (allCode …) = 1274 := by with_unfolding_all conv_lhs => reduce`;
- `u32_add_x86_concrete`, the every-a theorem, with the proof kept in attempts/ConcreteEveryA.lean, on `bytes_u_red`;
- `#check` of it and `#print axioms` of both.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| FR1 | `bytes_u_red` closes within the bound, axioms at most propext, Classical.choice and Quot.sound (no `Lean.ofReduceBool`). | the bf log | a timeout, an error, or another axiom | blind, moderate confidence |
| FR2 | `u32_add_x86_concrete` closes. The kernel's statement keeps exactly `ha`, hD, hrip, hs and hev (plus the implicit lay, m, s, aR, σ' and w). Axioms are the standard three. | the bf log | another hypothesis, an error, or another axiom | blind |
| FR3 | 1 build, then 1 more to move both into the library green: 2 in all. | `saltbuild EXIT=` | more than 2 | blind |

**What would show this file wrong:** a row edited after the build file is committed.
