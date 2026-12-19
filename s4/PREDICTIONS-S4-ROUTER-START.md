# PREDICTIONS — the start state of the router's test is the theorem's

Pinned 2026-12-19, off b6bf1268, before any line of the check for the router is written.

**Why.** `RESULTS-S4-ROUTER.md` and `RESULTS-S4-ROUTER-AT.md` both say that the C file `run_router.c` sets up the registers and the memory of the
theorem's start state, `DriverCall`, and that this is read, not proved. For DEFLATE a script now checks the same thing
(`RESULTS-S4-DEFLATE-AT.md`). This row does it for the router.

## The check
`run_router.c` is compiled unchanged but for one macro, which writes the memory out when the parent has waited for the child. The router's image is replaced
by a probe, which stores the registers it finds at the code base and returns. For each world, these are compared with the layout that
`RouterAt.lean` prints and with the world's cells:
- rip, r14, rbx, r12, rsp;
- the two bounds in the control block, the two words of the capability, and the word at rsp0, which must be a canonical address (the theorem takes any);
- the 87 cells of the region.

The cells come from the worlds file, which is what Lean reads. A new lemma in `RouterAt.lean`, `start_words`, says that in every machine in `DriverCall` for
that world the word of cell i is the world's cell i, for i below 87.

## Predictions
- **RS1.** `start_words` elaborates, on the three standard axioms, and nothing else in `RouterAt.lean` changes.
- **RS2.** All 1,357 worlds of the two populations at full room: every field and every cell is equal.
- **RS3.** The 220 runs of the committed room run (five worlds, every room): the same, with the two bounds at `env0` − er and `rsp0` − sr.
- **RS4, the controls.** Each of the nine wrong start states of RR6, on one world. The check names exactly:

| the change | named |
|---|---|
| ENV bound 0 | the word at CB + 16 |
| STACK bound 0 | the word at CB + 24 |
| r12 8 too low | r12 |
| rsp 8 too low | rsp, and the word at rsp0: the return address is then one word lower |
| r14 8 too high | r14 |
| rbx 8 too high | rbx |
| capability base 8 too high | the word at env0 |
| length 86 | the word at env0 + 8 |
| length 88 | the word at env0 + 8 |

Two of the nine, the bounds at 0, are the ones that the 1,165 worlds at full room could not see.
