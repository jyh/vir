# RESULTS — the start state of sudo's test is the theorems' (STATUS-vir row 990)

The predictions are `PREDICTIONS-S4-SUDO-START.md`, pinned at 5f676136 before any line of the check was written. This page scores them.

**In one line:** on every one of the 1,003 inputs of sudo's test, the registers and the memory that `run_sudo.c` sets up are those of `DriverCall`, the
start state of `unesc_x86`, `unesc_x86j_out` and `unesc_p1_x86_value`; the check names each of thirteen wrong start states; and on 29 of the inputs,
those with size 0, no theorem applies, because no store has a region of 0 cells.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SST1 | `start_cells` green on the three standard axioms, in at most three builds; a copy that reads cell i + 1 is red | **HOLDS** | bf-1206 `saltbuild EXIT=0` at the first build, `[propext, Classical.choice, Quot.sound]`; the copy, bf-1207, `saltbuild EXIT=1`, 1 error, at its `exact` (attempts/SudoStartRed.lean:40) |
| SST2 | 1,003 inputs: 11 fields equal, a canonical word at rsp0, 30,367 cells equal | **HOLDS** | 1,003 of 1,003 |
| SST3 | the theorems' premises on the input hold on 974; the other 29 are those with size 0 | **HOLDS** | 974 of 1,003; 29 fail, and they are the 29 with size 0 |
| SST4 | each of thirteen wrong start states is named, and nothing else is | **HOLDS** | thirteen of thirteen |

**Run it again:** from `brownfield/`, `SALTBUILD=… ./logged-build.sh NAME s4/SudoStart.lean` (12 seconds at bf-1206, its imports built), then
`python3 -B s4/start_sudo.py logs/NAME.log WORK`, 4.4 seconds on a second run, whose output was byte-equal to the first. The runs of record are
bf-1206 and `s4/logs/s4ss-001.log`.

## How it looks
`run_sudo.c` is compiled unchanged but for one macro, which writes the state out when the parent has waited for the child. The program's image is
replaced by a probe of 37 bytes, master's router probe, which stores the registers it finds at the code base and returns; the five words it stores are
set to 0 after each read. The cells are read at the addresses that `SudoStart.lean` prints, `scaleLay fr` and `scaleLay ua`, not at the C file's. The
layout's numbers in `SudoStart.lean` are typed from the C file's `#define`s; what is checked is that the machine meets them. `start_cells` says that in
every machine in that `DriverCall`, under the theorems' own premises on σ, the word of cell i of each region is the region's cell i: so the cells
compared are the ones the theorems speak of.

## What the 29 inputs with size 0 are
They are inputs of addendum 1 of `PREDICTIONS-S4-SUDO.md`, with a size below the one sudo's caller computes (`s8`, `s9`, `s18`, …). The C file passes
user_args with `size` cells, so the theorems' `Lu` is 0; `Store.WF` (l2/VIRL2/Store.lean:28) asks every live region for at least one cell. So no
σ meets the premises, and no theorem says anything of these runs. They are 29 of the 180 runs of SD9 where the fixed C returns NULL: there both fixed
programs return NULL by the test alone. They are in no population of SD4. A theorem for them would need a user_args of at least one cell, with size 0
passed beside it; the test does not do that.

## Limits
- **`DriverCall` is all that is compared.** It says nothing of the other registers and the flags, nor of the cells outside the two regions (the test's
  model of the original program reads the cells behind the arguments as 0; that is the test's, not a theorem's).
- **The theorems' code premises are not checked here:** where the code is and its bytes, canonical code addresses, the result buffer's need, the
  stub's return point; the program changes with size and k. `Ly.Ok` is proved since addendum 1, below.
- The probe is not the program: that each program is then called in the same state rests on the C file being the same but for the image.
- The word at rsp0 is only asked to be a canonical address, which is what the theorems ask.
- The premises on the input (SST3) are decided by the script, not by Lean.
- The runs are under Rosetta 2, not on an x86-64 processor.
- No non-author read yet.

## Addendum 1: the layout premise at these addresses
Predictions: addendum 1 of `PREDICTIONS-S4-SUDO-START.md`, pinned at d97710dd before any line of it was written.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SSL1 | `layU_ok` green on the three standard axioms, in at most three builds; nothing already in the file changes | **HOLDS** | bf-1208 `saltbuild EXIT=0` at the first build, `[propext, Classical.choice, Quot.sound]`; lines added only, and the layout line is bf-1206's byte for byte |
| SSL2 | a copy whose regions need start only at cb's cell is red at exactly `cb_live` | **HOLDS** | bf-1209 `saltbuild EXIT=1`, 1 error, attempts/SudoStartLayRed.lean:139, the `cb_live` field |

`layU_ok`: for every store whose regions are placed, well formed, hold in-range cells and start at or after fr, run_sudo.c's layout with the
theorems' live set meets `Lay3.Ok`: ENV, STACK, the result buffer, the control block and the live cells are pairwise apart, and the live cells are
separate (`sep_of_layout`). The bound is not tight: a live region may start anywhere above the control block's last byte. **Limit:** that the test's
two-region store is well formed and placed is SST3's script, not a Lean proof; the code premises stay open.
