# STATUS-vir row 516: T lifts clang -O0's short-circuit `phi` (C `&&`, `||`) — predictions, pinned BEFORE any T change

Written 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. **When this file is committed, T is unchanged, and the
two probes below have not been run through T.** The writer is also the builder.

## What it is
RESULTS-T-LAYER Addendum 2 left one named limit: C's `&&` brings a `phi`, which T rejects. At -O0 clang compiles
`(a > 0) && (b > 0)` to two compares and a merge block whose first instruction is `%2 = phi i1 [ false, %entry ], [ %cmp1, %land.rhs ]`.
`||` is the same shape, with `true`. A phi is the only SSA value that crosses a block boundary at -O0. Every other value goes
through an alloca slot, which T already carries in the dispatcher's state.

## The design (DEFAULTS)
- **A phi is a state slot.** Its value is written on EACH incoming edge, by that predecessor's `jump`, from the phi's incoming operand
  for that predecessor: a constant, or an SSA value of the predecessor block. In the merge block the phi binds its name to the
  slot's projection, with no code. Edges into blocks that do not own the phi pass the slot through unchanged.
- **Only what the probes need:** a phi of type `i1` (a bool) at the head of a block, with constant or register incomings. Any other
  phi is still REJECTED, by name.
- **The probes** are `probes/int/land.c` and `probes/int/lor.c` (`int32_t f(int32_t a, int32_t b) { return (a > 0) && (b > 0); }`,
  and the same with `||`), compiled by object/CMD.txt's O0 line. They join probe_layer's SCALAR list with inputs that cover both
  edges of each phi.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| PH1 | **Red first:** at T as committed, land and lor are REJECTED in both modes (int and layer), and the rejection names the `phi`. | T's own output line | either is accepted, or rejected for another construct | blind |
| PH2 | After the change, land and lor are ACCEPTED in both modes, and probe_layer reads 0 disagree on them against native (ASan + UBSan). The 11 existing probes still read 0 of 57. | probe_layer's lines | any disagree | blind |
| PH3 | Default terms are unchanged: regen_cmp reads 15 of 15 EQUAL, and the selftest has 0 failed. A new selftest arm (A14) accepts land/lor and checks their interpreter answers against values derived from the inputs by C's rule. A mutant that swaps the phi's incoming values is KILLED by it. | regen_cmp; `--selftest`; the mutant's run | any differs, or the mutant lives | blind |
| PH4 | `run_diff --layer` still reads 400/400 on sum_copy and each plant (no phi there). | run_diff | any differ | blind |
| PH5 | S1 accepts T's layer terms for land and lor (`tl_frag_*`, `tl_lift_*` by `rfl`, `tl_s1_*` by `simp`, as TLLift.lean), in ≤ 2 bf builds. | the bf logs | > 2, or any fails | blind |
| PH6 | T's diff is ≤ 40 changed lines, the selftest arm excluded. | `git diff --stat` on llvm2s1.py, arm lines subtracted | > 40 | blind |

**Scoring:** at PH5's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after T's
first change for this row is committed.
