# STATUS-vir row 526: land at ONE input (a = b = 1), end to end from cpuU — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. Row 524 showed that land's facts do not close by
`rfl` at free a and b (RESULTS-TARGET-LAND). At fixed a and b they are CLOSED terms, decided by evaluation, as u32_add's were at
a = 5 (`u32_add_x86_concrete5`). This row gives the branching program its concrete instance. **When this file is committed,
neither file below exists.** The writer is also the builder.

## The objects
- `attempts/Land11Mut.lean`, the RED, built first: `bytes = 13279` at (1, 1) by `decide`, decided false. It is one less than
  the probe's sum (bf-078).
- `Brownfield/X86Land11.lean` (library, importing X86Witness):
  - land's C and P at (1, 1);
  - the byte count 13280, needW 8, the table's needs and stubHead by `decide` (maxRecDepth 200000, heartbeats bounded at
    4,000,000, as bytes5);
  - hcanon by `asm_at_le` and `canonical_of_lt`;
  - `land_x86_run11`: `land_x86_proved'` at a = b = 1 on layU, cpuU and `driverCall_u`. Its only hypotheses are the source run.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| L11a | The mutant build is EXIT=1 with exactly 1 error: `decide` proves `bytes = 13279` false. | the bf log, both orders | any other count | blind |
| L11b | `land_x86_run11` closes. Its printed explicit hypotheses are exactly the `Steps₂` run and `Atom.eval`. Its answer is `bits 32` of 1 (C's `1 && 1`). Axioms are at most propext, Classical.choice and Quot.sound. | the bf log | another hypothesis, an error, or another axiom | blind, moderate confidence (913 instructions in `decide`) |
| L11c | 2 builds. | `saltbuild EXIT=` | more than 2 | blind |

**What would show this file wrong:** a row edited after either file is committed.
