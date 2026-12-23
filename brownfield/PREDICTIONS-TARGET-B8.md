# STATUS-vir row 521, step 4: a witness Cpu for the calling contract on layU — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. `u32_add_x86_concrete5` and `u32_add_x86_concrete`
keep `hD : DriverCall layU [] m s` and `hrip : s.rip = base0`. If no `Cpu` satisfied both, the theorems would be vacuous. evidence's
READ-521 found by reading that no field of `DriverCall` conflicts with `layU`. This step builds the witness. **When this file is
committed, neither file below exists.** The writer is also the builder.

## The objects
- `attempts/WitnessMut.lean`, the RED, built first: the witness with ONE declared defect. ret0 is written at rsp0 + 8, not
  at rsp0, so `DriverCall.ret` (`rd mem rsp0 = ret0`) is decided false.
- `Brownfield/X86Witness.lean` (library):
  - `memU`: three 8-byte writes to `Mem.empty` (ret0 at rsp0, envLo at cb + 16, stkLo at cb + 24);
  - `cpuU`: regs r14 = buf, rbx = cb, r12 = env0, rsp = rsp0 (others 0), rip = base0, mem = memU;
  - `driverCall_u (m) : DriverCall layU [] m cpuU`, for EVERY S2 memory m. Its 12 fields:
    - `stopped`, the three memory words, `hi` and `stk` by `decide`;
    - the four registers by `rfl`;
    - `rep` (live is empty) and `words` (ρ₀ = []) vacuously;
  - `u32_add_x86_run (a) (ha)`: `u32_add_x86_concrete` at `s := cpuU`. Its only hypotheses are a's range and the source run.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| W1 | The mutant build is EXIT=1 with exactly 1 error, counted in both orders: the `ret` field, decided false. | the bf log | any other count or place | blind |
| W2 | `driverCall_u` closes with all 12 fields as stated. | the bf log | any field needs more | blind |
| W3 | `u32_add_x86_run` closes. Its printed statement has, as explicit hypotheses, exactly `inRange a = true`, the `Steps₂` run and `Atom.eval aR = some w`. Axioms are at most propext, Classical.choice and Quot.sound. | the bf log | another hypothesis, an error, or another axiom | blind |
| W4 | 2 builds: the red, then the library file green. | `saltbuild EXIT=` | more than 2 | blind |

## What this does NOT claim
- That a FINISHING source run exists for each a (`hs`). The theorem is partial correctness of the run it is given, as every
  theorem in this tree is.
- Anything about an `s` other than `cpuU`. Every `DriverCall` state is covered by `u32_add_x86_concrete` itself.

**What would show this file wrong:** a row edited after either file is committed.
