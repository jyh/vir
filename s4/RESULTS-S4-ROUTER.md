# RESULTS — S4 for the message router: the compiled program as bytes, decoded, and run against its Lean source

The predictions are `PREDICTIONS-S4-ROUTER.md`, pinned at 1586807b before any instruction of the compiled router was printed. Its
Addendum 1 is pinned at 3e4f4644, before RR6 and RF11 were measured, and Addendum 2 at 6c0bafb4, before RF12 was. This page scores
them. Nothing proved is edited, and no theorem is added.

**In one line:** the router that the compiler emits is 731 instructions, 3,165 bytes. The bytes decode to exactly the instructions of
the Lean `Program`. Called on 1,165 test worlds, they end in the same state as the Lean source program on every one: the same status,
and all 87 memory cells equal.

**The second program** is the router without its index checks, which `K7.router_triple_x86_proved_p` covers when sender and topic are
below 4. It is 651 instructions, 2,805 bytes, and it agrees on all 941 worlds that meet that premise.

**The theorems that speak of the memory**, for a capability at any base, are the tied ones, `K7.router_x86_tied` and
`K7.router_triple_x86_proved_tied_p`, about the same two programs. The untied ones named above relate the result and the status, and not
the cells (errata/ERRATA-COMPILER.md, E-C4). For a capability at 0 there are also `K7.router_R4_x86`, which gives DONE and
all 87 cells when sender and topic are below 4 and the wire cells are bytes, and `K7.five_exits` and `K7.exit_code_all`, for the CODE cell.

## What was run
- **Everything again:** `s4-router.sh NAME WORK`, then `reds_router.py` and `reds_loader.py`. About 25 seconds for the first.
  Run s4r-004 is the one scored here. Its logs are `logs/s4r-004-{a,b,u,o}.log`, each `saltbuild EXIT=0`.
- **The tables:** `S4-ROUTER-EXPECTED.tsv` is Lean's, `S4-ROUTER-RUN.tsv` and `S4-ROUTERU-RUN.tsv` are the native runs, and
  `S4-ROUTER-RES.tsv` is the room run. The script makes each one again and compares it with the committed file.
- **The machines:** an Apple-silicon Mac running x86-64 code through Rosetta 2, and, by `.github/workflows/s4-router.yml`, three
  x86-64 processors: an Intel Xeon Platinum 8573C (run 50469825954 at bbe79761), an AMD EPYC 7763 (run 50470271361 at a8265af8) and an
  Intel Xeon Platinum 8370C (run 50470962259 at db76248d). On all four, 1,165 of 1,165 worlds agree.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| RF1 | 731 and 651 instructions, with a count for each of 15 operations, derived by hand from the generator | **HOLDS** | all 15 counts, in both programs |
| RF2 | the decode agrees, N of N | **HOLDS** | 731 of 731 and 651 of 651; both end where `bytes` says |
| RF3 | the five inputs of `five_exits` give CODE 1, 2, 2, 2, 0 | **HOLDS** | as predicted, each DONE |
| RF4 | status and all 87 cells equal the source run's | **HOLDS** | 1,165 of 1,165: 940 DONE, 164 FAULT, 61 OVF; nothing outside the declared memory changed |
| RF5 | deepest ENV 208 bytes, STACK 40, BUF 5 words | **HOLDS** | 208, 40, 5 |
| RF6 | `envM` 35, `frD` 1, `needW` 5 | **HOLDS** | 35, 1, 5 |
| RF7 | the RES exit's thresholds, and the cells written by then | **HOLDS** | 220 of 220 runs; 95 give RES |
| RF8 | the unchecked router, sender and topic below 4 | **HOLDS** | 941 of 941 |
| RF9 | the DEFLATE image is unchanged | **HOLDS** | `s4.sh` run s4-007: image and per-stream table byte-equal to the committed ones |
| RF10 | on an x86-64 processor the tables are byte-equal | **FALSE** | on the Intel runner every world agreed, but the table printed a register that the runner had not set (Addendum 2); it stopped there |
| RF11 | which instructions run | **HOLDS** | checked: 727 of 731 on the worlds, and the other four (the RES exit) with no ENV room; unchecked: 643 of 651 |
| RF12 | with that register set: local tables unchanged, the runner's three byte-equal to them, RR2 to RR6 red there | **HOLDS** | on the AMD runner; set to another value, the register changes exactly 20 rows |

## The controls
| id | the change | predicted | measured |
|---|---|---|---|
| RR1 | `add rax, rcx` printed with the wrong register | exactly its 13 instances | 13, nothing else |
| RR2 | the first index check's `jge` becomes `jl` | class w all FAULT | so; 1,001 of 1,165 worlds differ, all but the 164 that should read FAULT |
| RR3 | the length test's 24 becomes 25 | exactly the 597 worlds with LEN 24, each CODE 1 | those 597, each CODE 1 |
| RR4 | one expected cell is changed | that world and no other | that world and no other |
| RR5 | the unchecked router outside its premise | at least 1 of 224 differs | 164 differ: 120 die on a bad address and 44 return DONE (on the AMD runner, 125 and 39) |
| RR6 | one field of the start state is wrong, nine ways | seen or not seen, as the table in Addendum 1 says | nine of nine as predicted |

## What the runs show
- **RES is not a transaction.** If ENV runs out on the emit path, the router can return RES after it has already written cells. With
  144 to 184 bytes of room the sender's token is taken. At 160 to 184 the CODE cell also reads 0, the code of an accepted message, and at
  176 and 184 cell 2, the payload's offset, is written too (RF7 calls that cell "the length"). So a caller must trust no cell unless the
  status is DONE.
  - The router's theorems do not warn of it: their RES clause gives the status and says nothing of the memory. `S3.s3_refines_lower3`
    does (the memory is the reached state's). RF7's remark credits "the theorem"; it is true of that one only.
  - With at least 192 bytes of ENV and 32 of STACK no run gave RES. The bounds that Lean proves enough are 280 of ENV together with 48 of
    STACK (`S3.resWhy_false`). `k7/`'s theorems apply it only for a capability at 0, and `RouterAt.lean` at the address used here.
- **The premise of the unchecked router is needed.** Outside it, 44 worlds return DONE where the source program has no step. Four of them
  accept the message: their wire cells are not bytes, and an index far below 0, times 8, wraps to an authorised cell. How many of the 164
  die depends on what the process has mapped at the wild address, so that split is a fact about one process.
- **A right answer does not vouch for the loader.** With ENV's or STACK's low bound set to 0, all 1,165 worlds still agree. Only the room
  run sees those two mistakes. It is why RF7 is part of the test. The other seven mistakes show in both runs.

## What went wrong on the way
- The first elaboration of `RouterOracle.lean` failed on two casts and a missing equality instance (log s4r-002-o). It wrote no table.
- **RF10 was false because of the runner, not the router.** In 20 worlds the program leaves before it first writes r13, and the table
  printed what the C compiler had left there. The theorem's start state does not speak of r13, and no comparison read it.
- `score_router.py` first crashed while printing its summary, because it read the wrong columns. The comparison of the worlds had
  finished by then; it was run again with the fix and gave the same count.

## Limits
- **It is a test on 1,165 worlds.** The theorem covers every world. The test covers the step from instructions to bytes, which the
  theorem does not.
- **The capability is at REGION / 8**, not at 0 as in `five_exits`, because no process can map address 0. `K7.router_x86` holds at every
  base. That its layout premises hold at the addresses used here is proved in `RouterAt.lean` (`RESULTS-S4-ROUTER-AT.md`). That the C file
  sets up the registers and the memory of the theorem's start state is read, not proved. *(2026-12-19, later: a script
  checks it now, in every run: `RESULTS-S4-ROUTER-START.md`.)*
- **The C loader and XED are trusted.** RR6 is what is known of the loader's mistakes. No second decoder was run.
- **RF11 says which instructions run**, not which conditional jumps go both ways. Some reachable branches are never taken in these
  worlds. All 164 FAULTs stop at the ACL load, so the index check of the bucket load never rejects. A sender of 4 with a topic below 4
  would reach it. The non-author read lists six additions where no world overflows. *(2026-12-19, later: a second
  population takes them, and the 43 jumps that still go one way are named: `RESULTS-S4-ROUTER-COVER.md`.)*
- **"Nothing outside changed" is checked in five places:** the pages of ENV, STACK, BUF, the control block and the region. The rest of the
  process is not looked at. The unchecked router was not run with small rooms.
- **The theorem is about one version of the compiler.** `k7/` pins it at 859bce8b. The compiler on master has changed since, and at
  2e1bf2ec it emits the same bytes (`RESULTS-S4-MASTER.md`).
  *(2026-12-19, later: the same theorems are proved over this tree's compiler too: `RESULTS-S4-MASTER-THEOREMS.md`.)*
- **Three x86-64 processor models**, each in a virtual machine. On the first, the job ran the checked router on the worlds and stopped at
  RF10, before its other steps. On the other two it ran to the end.
- The router serves one fixed layout: 4 senders, 4 topics, 64 wire bytes, each cell one 8-byte word.
- A non-author read found one false sentence here: it said that a message is not reported as accepted at RES. The text above is the
  corrected one. The other remarks of that read are the limits on branches and on "outside". No speed figure.
