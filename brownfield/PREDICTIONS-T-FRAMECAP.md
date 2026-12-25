# PREDICTIONS — STATUS-vir row 593: T's `--frame-cap` (DESIGN-ALLOC route (B), step 1)

Pinned 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, BEFORE tools/llvm2s1.py is edited. Its blob at this
pin is HEAD's. T is Python, so this row runs no Lean build.

## The change (to be made after this pin)
- `translate(…, framecap=False)` and the CLI flag `--frame-cap`. Off by default.
- When it is on, an entry-block `alloca [N x iK]` emits NO `alloc`. The array's cap keeps the state slot's projection, as a
  pointer parameter's does. The entry tuple seeds that slot with the cap constant `('cap', 'ARG_<array>')` in place of the
  placeholder `('int', 0)`. The `free`s before each `ret` are not emitted.
- Under `--cap-var`, that constant becomes the Γ₀ variable `CAP_<array>` by the existing pass, unchanged. `--poison`'s stores still
  go to the array's cap.
- Nothing else in T changes. The interpreter needs no change, since a caller-provided cap is already an argument
  (`args['buf'] = ('cap', base)` with `R[base] = 16`).
- Selftest arm **A23** is added: shape and runs (below).

## The instrument (committed with this pin): tools/t_unchanged.py
- Two copies of T, every .ll file (object*/ and probes/*/, 56 files), and all 64 settings of translate's six flags. A run's
  outcome is the accepted term, its info, its table and lean_file's text, or the rejection message.
- **Measured before this pin:**
  - HEAD against itself: 3,584 runs (2,208 accepted, 1,376 rejected), 0 differ, rc 0.
  - **Its control:** a copy of HEAD with the two free names renamed (`fr_` → `fx_`, 2 lines) differs on **320 runs**, rc 1. They
    are exactly every run of the 5 files whose accepted terms free an array: object/plant_R1.O0, object/plant_R2.O0,
    object/sum_copy.O0, probes/int/copy_len.O0 and probes/uninit/read_unwritten.O0 (5 × 64).
  - HEAD's selftest: `llvm2s1 selftest: 0 arms failed`, rc 0.

## Predictions
| id | prediction |
|---|---|
| FC1 | **Off by default, byte-unchanged:** t_unchanged.py HEAD vs the edited T, 3,584 runs, **0 differ**, rc 0. |
| FC2 | **Its control, the flag ON:** `--new-kw framecap=True` against HEAD differs on **exactly 320 runs**, exactly the 5 files above, rc 1. Every run HEAD rejects is rejected with the same message, since T's dangling and escape checks do not read the alloca's code. |
| FC3 | **A23, shape:** sum_copy under `--layer --no-default --cap-var --frame-cap` has 0 `alloc` and 0 `free` letOps, `info['capvar']` = {ARG_src, ARG_buf}, and the buf slot holds a cap at every jump: the entry tuple's slot is `CAP_buf`, and no jump puts an `int` constant in it. |
| FC4 | **A23b, runs:** for n in −2…20 and three data patterns, with the frame's 16 cells pre-filled with 171 (junk), sum_copy's frame term and HEAD's alloc term (same flags, `--frame-cap` off) both end `done` with EQUAL values. plant_R1's frame term at n = 16 and plant_R2's at n = 17 end stuck at a STORE index fault, as their alloc terms do. |
| FC5 | **Mutants, each a scratch copy of the edited T:** M1 keeps the frees, and reds A23 only. M2 keeps the `('int', 0)` placeholder, and reds A23 and A23b (block 0 then stores through an int). The selftest's other arms stay green under both. |
| FC6 | **The whole selftest is green after the change:** `0 arms failed`, rc 0, with A23 and A23b in it. |
| FC7 | **One output for stage 0a:** T writes `TL_sum_copy_fcv` (`--layer --no-default --cap-var --frame-cap --name tl_sum_copy_fcv`). Its header names Γ₀ with both caps, and its body has no `.alloc` and no `.free` (counted). The file is committed with RESULTS, and stage 0a's probe is the next pin. |
| FC8 | **Edits:** after this pin, only tools/llvm2s1.py changes among existing files. RESULTS-T-FRAMECAP and the TL file are added. |

## What would show this file wrong
- a default-off run that differs;
- the flag changing a REJECTED outcome;
- a frame term whose value differs from the alloc term's on any input;
- a planted overflow that stops faulting under the frame;
- this file edited after T is edited, except by a dated addendum.
