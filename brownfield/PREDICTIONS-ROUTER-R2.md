# STATUS-vir row 528, piece R2: the router's WITNESS machine — predictions, pinned BEFORE any R2 library line

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`, after R1 (RESULTS-ROUTER-R1, e32cc67) and the probe
PRICE-ROUTER-CONCRETE asked for first. The probe is k7/attempts/RouterR2Probe.lean on the main tree's local `router-concrete`
(de7562d), and it is GREEN at k7-043. **What the probe settled:** the 87 cells are written by a recursion on n (`cellsMem`). Two
lemmas carry them: `cell_apart` (distinct cells are apart for ANY base, since BitVec addition cancels) and `cells_read`. The
driver's five words go concretely on top (`memR`). ret0's read and a cell read each closed in one build. So the price's risk,
reading through 87 symbolic writes, is gone by construction rather than by elaborator effort. **When this file is committed, no
R2 library line exists.** The writer is also the builder. Builds run on box-2 (helm XF @118,734,133), at the sha the branch
was pushed with and checked by `rev-parse` before each run (k7-042 was a non-verdict for want of that check).

## The objects (R2 appends to k7/K7/RouterConcrete.lean; the red is k7/attempts/RouterR2Mut.lean, built FIRST)
- The probe's `cellsMem`, `cell_apart`, `cells_read` and `memR`, moved into the library unchanged.
- `cpuR σ p b`: regs r14, rbx, r12, rsp := layR σ's buf, cb, env0, rsp0; rip := b; mem := memR σ p. (rip is a parameter;
  R3 fixes it.)
- `driverCall_r : DriverCall (layR σ) (capWords scaleLay p 87) (scaleMem σ) (cpuR σ p b)`, under
  `hR : σ.R = Finmap.singleton p 87`, `hpl : Placed σ` and `hwin : p + 87 ≤ 0x2000000`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| RW1 | `driverCall_r` closes on exactly hR, hpl and hwin. It needs **no** RegionAt, σ.WF or CellsInR, because memR writes each cell from `scaleMem σ` itself, so `rep` holds with no bridge from f. | the statement in the source | another hypothesis | blind |
| RW2 | **No new lemma beyond the probe's** (cellsMem, cell_apart, cells_read, memR) plus `cpuR` and `driverCall_r`. The five word fields (ret, cb16, cb24, words at j = 0 and 1) close by `readN_writeN_apart` frames through the concrete writes above them (Apart by `simp only [layR]` and bv_omega), then `readN_writeN`. `rep` is probe_cell's route after `hR` fixes the region. **No field reads through a cell write except `rep`.** | the source | a field needing another lemma, or an unrolled cell write anywhere | blind |
| RW3 | stopped, r14, rbx, r12 and rsp are `rfl`. hi and stk are `decide` after σ leaves the goal (`simp only [layR, capWords]`). | the source | another method | blind |
| RW4 | **The red** (memR's ret0 written at rsp0 + 8, one word too high, as row 521's W1) has **exactly ONE error, in driverCall_r's `ret` field**, at its closing `readN_writeN`. Every other field and probe lemma is untouched. | the red's log | 0 errors, more than 1, or one elsewhere | blind |
| RW5 | Axioms at most propext, Classical.choice and Quot.sound. **R2 ≤ 120 library lines, ≤ 3 builds after the probe** (the red, then the library at most twice), each `ticket P1` on a committed, rev-parse-matched sha. | `#print axioms`; the logs | another axiom; more lines or builds | blind |

**What would show this file wrong:** a row edited after the library's R2 lines or the red are committed.
