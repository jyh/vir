# STATUS-vir row 526: land at a = b = 1, end to end from cpuU — scored (PREDICTIONS-TARGET-LAND11 L11a–L11c)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. The predictions precede the mutant (fd02964) and the
library file (f54e358). The writer is also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| L11a | bf-081 (attempts/Land11Mut.lean), EXIT=1, exactly 1 error in both orders. At `:17:2`, `decide` proved land's byte count at (1, 1) `= 13279` false, in 13 s at the bounded limits. | **HOLDS** |
| L11b | bf-082, EXIT=0, 0 errors in both orders and by plain `grep -c`. `bytes11` (= 13280, by `decide`) is `[propext]`. `land_x86_run11`'s printed explicit hypotheses are exactly the `Steps₂` run and `Atom.eval`. Its answer is `bits 32` of `if 0 < 1 ∧ 0 < 1 then 1 else 0`. Axioms `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| L11c | 2 builds (bf-081, bf-082). | **HOLDS** |

## What it settles
- **A branching program reaches the x86 machine from a concrete state.** For `land` (C `&&`, two branches, a phi) at one input,
  every premise of the proved compiler is discharged, and the run starts at the same `cpuU` as u32_add's. The facts are:
  - the layout's 18;
  - canonical code addresses;
  - the code size, 13,280 bytes;
  - the buffer needs, 8 and 13;
  - the stub's return point;
  - the calling contract.
- **The split is clean.** The facts that need evaluation are closed `decide`s at a fixed input (seconds), and the proofs are
  row 521's, unchanged. Only "for every input" is what does not scale (RESULTS-TARGET-LAND).

## What this does NOT claim
- Any input but (1, 1). The every-input theorem for land waits on a size method whose cost does not grow with the elaborator's
  term (RESULTS-TARGET-LAND).
- That a finishing source run exists. This is partial correctness, as everywhere here.
