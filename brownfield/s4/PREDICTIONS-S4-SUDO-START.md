# PREDICTIONS — the start state of sudo's test is the theorems' (STATUS-vir row 990)

Pinned 2026-12-19, off d3389858, before any line of the check is written.

**Why.** `run_sudo.c` sets the registers and the memory by hand before it calls each of the four programs of `PREDICTIONS-S4-SUDO.md`. The three
theorems behind them, `unesc_x86` (S2B/X86Uv.lean:51), `unesc_x86j_out` (S2B/X86OutUj.lean:15) and `unesc_p1_x86_value` (S2B/X86Up.lean:51), ask for
one start state, `S3.DriverCall Ly [scaleLay fr, Lf, scaleLay ua, Lu] (scaleMem (σ ⊎ σf)) cpu` with `cpu.rip = base`, where σ is the arguments' region
∗ user_args' region. That the C file builds it was read, not checked. Master's `s4/start_router.py` checks the same thing for the router; this row
does it for sudo, in the same way.

## The check
`run_sudo.c` is compiled unchanged but for one macro, which writes the state out when the parent has waited for the child. The program's image is
replaced by a probe, which stores the registers it finds at the code base and returns; it changes no other memory, and its stores are cleared after
each read, so a run where it did not run cannot pass. For each input of `sudo_test.py`, these are compared with the layout that a new Lean file,
`s4/SudoStart.lean`, prints, and with the input:
- rip, r14, rbx, r12, rsp;
- the two bounds in the control block; the four words at env0 (the arguments' address, n, user_args' address, size); and the word at rsp0, which
  must be a canonical address (the theorems take any);
- the cells of the two regions: cell i of the arguments, for i below n, is the input's byte i; cell i of user_args, for i below size, is 0.

The layout's numbers are typed into `SudoStart.lean` from the C file's `#define`s, as `RouterAt.lean` does; the check is that the machine meets them.
A lemma there, `start_cells`, says that in every machine in that `DriverCall`, under the theorems' own premises on σ, the word of cell i of each
region is the region's cell i. So the cells compared are the ones the theorems speak of.

## Known when this was pinned
The C file, the three statements, `DriverCall` (s3/S3/Place3.lean:210), `Store.WF` (l2/VIRL2/Store.lean:27), master's start_router.py and
start_router.c. A script over `sudo_test.inputs()` (no program run): 1,003 inputs; 19,397 cells of arguments and 10,970 of user_args; n from 3 to 43,
size from 0 to 34; 29 inputs with size 0.

## Predictions
- **SST1.** `start_cells` elaborates on the three standard axioms, in at most three builds. A copy of it that reads cell i of the arguments as the
  region's cell i + 1 is red, at that copy only.
- **SST2.** All 1,003 inputs: every one of the 11 fields equal, the word at rsp0 canonical, and all 30,367 cells equal.
- **SST3.** The theorems' premises on the input, decided by the script from the input alone: k zero-ended arguments in the n bytes (`Seg` with
  k = |zs|, zs ≠ []), every byte at most 255, size and k in range, a region at each of fr and ua that is placed and disjoint. They hold on 974 of the
  1,003 inputs. The other 29 are the inputs with size 0: the C file passes Lu = size = 0, and `Store.WF` asks each region for at least one cell
  (`pos`), so there is no σ and no theorem speaks of those runs.
- **SST4, the controls.** Each of these thirteen wrong start states, on the input V1. The check names exactly:

| the change | named |
|---|---|
| ENV bound 0 | the word at CB + 16 |
| STACK bound 0 | the word at CB + 24 |
| r12 8 too low | r12 |
| rsp 8 too low | rsp, and the word at rsp0 (it is then the stack's pattern, not an address) |
| r14 8 too high | r14 |
| rbx 8 too high | rbx |
| the arguments' address 8 too high | the word at env0 |
| n one less | the word at env0 + 8 |
| user_args' address 8 too high | the word at env0 + 16 |
| size one more | the word at env0 + 24 |
| the arguments' cell 0 one more | that cell |
| user_args' cell 0 set to 1 | that cell |
| the program placed and entered 4,096 bytes above the base | rip |

**Not claimed.** That the start state is all the theorems ask: their premises on the code (where it is, its bytes, canonical addresses) and the layout
premise `Ly.Ok` are not checked here. The other registers and the flags. The cells outside the two regions. The probe is not the program: that each
program is then called in the same state rests on the C file being the same but for the image. The runs are under Rosetta 2.
