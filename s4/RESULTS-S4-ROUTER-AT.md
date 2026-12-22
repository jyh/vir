# RESULTS — the router's theorem at the addresses S4 uses

The predictions are `PREDICTIONS-S4-ROUTER-AT.md`, pinned at aff875be before any line of `RouterAt.lean` was written. This page scores
them. The file is `s4/RouterAt.lean`. Nothing proved is edited, and no file of `k7/` changes.

**In one line:** where the test's Lean oracle says DONE, the machine model, started in `DriverCall`'s start state at the test's addresses, is
proved to return DONE with the oracle's 87 cells; where the oracle says FAULT, it is proved to return FAULT. That the C file starts the
processor in that state is checked by a script, not proved (`RESULTS-S4-ROUTER-START.md`).

That covers 1,104 of the test's 1,165 worlds. For the other 61, where the source arithmetic leaves the signed 64-bit range, the model is
proved to return OVF, or the status of the source run. The test showed OVF on all 61.

## What is proved
All of it is for any instruction lengths from 1 to 15 bytes, any canonical return address, any ENV room from 280 to 65,520 bytes, any STACK
room from 48 to 65,528, and any machine in `DriverCall` on the layout. An x86-64 instruction has at most 15 bytes, so the
assembler's lengths are among them.

| theorem | what it says |
|---|---|
| `layS_ok` | the layout premise `Lay3.Ok` holds at `run_router.c`'s addresses |
| `start_exists` | a machine in the start state exists, for every world |
| `length_k`, `length_u` | the code is 731 and 651 instructions, whatever the lengths are |
| `router_at` | a finishing source run ends DONE with its 87 cells, or OVF; a faulting one ends FAULT, or OVF; without OVF if the source stays in range; never RES |
| `want_done`, `want_fault` | the same, said of the oracle's own run on the test's own world |
| `want_done_u` | `want_done` for the unchecked router, with sender and topic in [0, 4) |
| `emit_done`, `emit_done_u`, `bad_fault` | closed instances: the emit world ends DONE with 0 at 0x200200000008 and 4 at 0x200200000298; a sender of 5 ends FAULT |

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| AT1 | green, on the three standard axioms | **HOLDS** | run s4at-005, `saltbuild EXIT=0`; the axioms of 12 theorems printed, none outside propext, Classical.choice, Quot.sound |
| AT2 | the kernel evaluates the counts with the lengths free | **HOLDS** | 731 and 651 |
| AT3 | no premise added, no bound moved | **HOLDS** | the statements are the pinned ones |
| AT4 | 1,165 worlds in range; 940, 164 and 61; 936 of 941; lengths 1 to 8 | **HOLDS** | Lean evaluates each theorem's premises on each world; the counts equal those of `S4-ROUTER-EXPECTED.tsv` |
| AT5 | eleven numbers of the C file equal the Lean layout's | **HOLDS** | 11 of 11 (`layout_at.py`) |

**Run it again:** `K7=… s4/s4-router-at.sh NAME`. Elaboration takes about 15 seconds. The script also checks that the oracle's definitions
are the same text in `RouterOracle.lean` and in `RouterAt.lean`. The controls are `reds_at.py`: one
elaboration for the five.

## The controls
Every control fails where it was predicted to. The prediction also said "and nowhere else", and that is **false for four of six**. Most of
the extra failures are the closed instances, which were given explicit statements after the pin, and which the prediction had not thought of.

| id | the change | predicted | fails in |
|---|---|---|---|
| AM1 | 280 becomes 272 | the ENV bound | `env_room`, and nothing else |
| AM2 | the region on ENV's low end | `layS_ok` at `env_live` | there, and `emit_done`, `emit_done_u`, whose statements give addresses as numbers |
| AM3 | no upper bound on the lengths | the bound on the code's bytes | `bytes_k` and `bytes_u`, and the three closed instances, which still supply the bound |
| AM4 | `want_fault` claims OVF | `want_fault` | there, and `bad_fault`, which is its instance |
| AM5 | the cell address 8 too high | the lemma that reads the cells | `cellAddr_p` and `cellAt_toNat`, and `emit_done`, `emit_done_u` |
| AM6 | BUF moved in a copy of the C file | `layout_at.py`, naming `buf` only | so: 10 of 11 equal, `buf` differs |

## What went wrong on the way
- Three runs were red before the first green one (s4at-001 to -003): a tactic that does not end on this type of 200 operations, terms that
  are equal but not spelled the same, and a theorem without its statement. None was a fault in a statement.
- The first green run (s4at-004) kept no axiom line, because `emit.sh` filtered them out. It keeps them now, and run s4at-005 is the one
  scored.
- The pinned page calls the proof obligations of AM3 and AM5 "the lemma". Each turned out to be two lemmas.

## Limits
- **At FAULT and OVF nothing is proved of the memory.** The test compares all 87 cells there too.
- **An expected OVF is not proved to be one.** `router_at` gives OVF or the source's status on those 61 worlds.
- **Between the theorem and the test there is still:** that the processor does what the x86 model does, that the C file sets up
  `DriverCall`'s registers and memory *(2026-12-19, later: a script checks this now, `RESULTS-S4-ROUTER-START.md`)*, and that the bytes are the program's (decoded, 731 of 731).
- **It is about the compiler at 859bce8b**, which `k7/` pins. *(2026-12-19, later: the same theorems are proved over this tree's compiler too: `RESULTS-S4-MASTER-THEOREMS.md`.)*
- `world` and the oracle's other definitions are copied, because `RouterOracle.lean` is not a library. The script compares the texts.
- *(2026-12-19, later: these theorems say "after some number of steps". `router_time` and `router_time_u`, in the section *A running time* of the same file, say at most 684:
  `RESULTS-S4-ROUTER-TIME.md`. `router_time`'s closed instance `emit_time` fails too under AM2, AM3 and AM5, as `emit_done` and `emit_done_u` do; `router_time_u`
  has none. A second read of #173 found that this sentence had said "their closed instance" and "the other closed instances": `bad_fault` fails under AM3 and AM4.)*
- Read by a non-author at 4fc45a7b (#168); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
