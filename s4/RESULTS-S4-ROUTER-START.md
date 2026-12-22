# RESULTS — the start state of the router's test is the theorem's

The predictions are `PREDICTIONS-S4-ROUTER-START.md`, pinned at cb53fd47 before the check was written. This page scores them.

**In one line:** in every run of the router's test, the registers and the memory that `run_router.c` sets up are those of `DriverCall`, the start state that the
theorem `S4At.router_at` asks for; and the check names each of nine wrong start states, two of which the test at full room could not see.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| RS1 | `start_words` is green on the three standard axioms, and nothing else in `RouterAt.lean` changes | **HOLDS** | run s4at-006, `saltbuild EXIT=0`; 12 lines added, one of them a `#print axioms`, and none removed |
| RS2 | 1,357 worlds at full room, every field and cell equal | **HOLDS** | 1,357 of 1,357: 10 fields and 87 cells each |
| RS3 | the 220 runs of the room run | **HOLDS** | 220 of 220 |
| RS4 | each of nine wrong start states is named, and nothing else is | **HOLDS** | nine of nine |

**Run it again:** `start_router.py logs/s4at-006.log WORK`, about 6 seconds after `router_worlds.py` has written both worlds files. The job `s4-router.yml` runs it
on an x86-64 processor: the same result on an AMD EPYC 9V45 (run 50480336251 at 60d29d97).

## How it looks
`run_router.c` is compiled unchanged but for one macro, which writes the state out when the parent has waited for the child. The router's image is replaced by
a probe of 37 bytes, which stores the registers that it finds at the code base and returns. `start_words` says that in every machine in `DriverCall` for a world
the word of cell i is the world's cell i.

## Limits
- **`DriverCall` is all that is compared.** It says nothing of the other registers and the flags.
- The probe is not the router: that the router's image is then called in the same state rests on the C file being the same but for the image.
- The word at rsp0 is only asked to be a canonical address, which is what the theorem asks.
- Read by a non-author at d60e04fb (#169); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
