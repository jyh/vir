# PREDICTIONS — a running time for the compiled router

Pinned 2026-12-19, off 5adbf7d5, before any Lean of this row is written and before the cost of either program is evaluated.

**Why.** `S4At.router_at` (s4/RouterAt.lean) says that the x86 model returns from the call with the right status and the right 87 cells after *some* number of
machine steps. It gives no bound. `RESULTS-S4-DEFLATE-TIME.md` gave the compiled DEFLATE one, with lemmas that name no program. This row uses them on the router.

The router is the easier case: it is one call that returns, not a loop that turns for ever. So the number is a running time in the plain sense: the call is
back within N instructions.

Nothing proved is edited. New text goes at the end of `s4/RouterAt.lean`. No file of `compiler/`, `s3/`, `k5/` or `k7/K7/` changes.

## What was known when this was pinned
Read in the sources; nothing was evaluated.
- The router's table of functions is empty (`F_tbl_nil`), and the checked program is 731 instructions, the unchecked one 651 (`length_k`, `length_u`).
- `K7.cheap_static` bounds any run of code that makes no call into the table by `tcost`, a function of the code alone: the sum along the code, the larger arm at each
  test. `K7.s3_refines_t` turns a word run of cost t into at most t + 3 machine steps.
- `router_at` gets its machine run in one place, a local lemma `lift`. The proof around it does not look at the number of steps.
- For the unchecked program `s3_refines_t` asks that no reachable state is a fault. The source theorem gives a run that ends DONE, and a word step has at most one result.

## The theorems
- **`router_time`**: the premises and the three parts of `router_at`, each "some number of steps" replaced by "some number of steps, at most NC". The checked router, every
  world: DONE, FAULT and OVF alike.
- **`router_time_u`**: the same for `want_done_u`, at most NU. The unchecked router, where the test's oracle says DONE, with sender and topic in [0, 4).
- **`emit_time`**: a closed instance. The emit world returns DONE, with its two cells, within NC.

NC and NU are numbers, printed in the statements.

**Not claimed.** Not seconds. Not the least bound, though it should be near it. Nothing about the unchecked router where it would read outside the region.

## Predictions
- **RT1.** All three are proved in this form, `saltbuild EXIT=0`, on propext, Classical.choice and Quot.sound only, with no premise added.
- **RT2.** NC is between 300 and 731. The code has no loop except the copy of a returned value, so a run should not take more instructions than the program has.
- **RT3.** NU is smaller than NC.
- **RT4.** At most 6 runs of Lean from this pin to the first green of the last theorem, the red ones counted.
- **RT5.** Counted by an interpreter of the committed machine code, over the 1,165 worlds of the checked program and the 941 of the unchecked one, no run takes more than
  its number.
- **RT6.** The longest checked run takes at least 85 % of NC, and it is a run that ends DONE.
- **RT7.** The interpreter's verdict, and the cells that it leaves, are those that the processor left, on every one of these worlds.

## Controls
Each is one change to a scratch copy. Predicted is the first declaration that fails.

| id | the change | fails in |
|---|---|---|
| RX1 | NC is one less | the lemma that states the cost of the checked program |
| RX2 | NU is one less | the lemma that states the cost of the unchecked program |
| RX3 | the three steps of the entry stub are left out | `router_time`, where the steps are added |
| RX4 | one byte of the committed machine code is changed | the interpreter's comparison with the processor's record |

If a step of the design cannot be proved, that step is the finding, and the results page will name it.
