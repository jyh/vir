# RESULTS — the start state of sudo's test is the theorems' (row 990)

The predictions are `PREDICTIONS-S4-SUDO-START.md`, pinned at 5f676136 before any line of the check was written. This page scores them.

**In one line:** on every one of the 1,003 inputs of sudo's test, the registers and the memory that `run_sudo.c` sets up are those of `DriverCall`, the
start state of `unesc_x86`, `unesc_x86j_out` and `unesc_p1_x86_value`; the check names each of thirteen wrong start states; and on 29 of the inputs,
those with size 0, no theorem applies, because no store has a region of 0 cells.
*(Corrected the same day, after the non-author read, its F5, F3 and F1: "those of `DriverCall`" means its nine fields that the machine holds; of
the other three, `stopped` is the model's flag and `hi` and `stk` are arithmetic on the layout, proved since addendum 2 (`layU_hi_stk`). "No store
has a region of 0 cells" needs `Placed` beside `Store.WF.pos`: the word 0 is also 2^64 · m cells; addendum 2 proves it, `sudo_size0`. And the 974
are for the premises the three theorems share; `unesc_p1_x86_value` asks two more of the input, and they hold on 515 of the 974.)*

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SST1 | `start_cells` green on the three standard axioms, in at most three builds; a copy that reads cell i + 1 is red | **HOLDS** | bf-1206 `saltbuild EXIT=0` at the first build, `[propext, Classical.choice, Quot.sound]`; the copy, bf-1207, `saltbuild EXIT=1`, 1 error, at its `exact` (attempts/SudoStartRed.lean:40) |
| SST2 | 1,003 inputs: 11 fields equal, a canonical word at rsp0, 30,367 cells equal | **HOLDS** | 1,003 of 1,003 |
| SST3 | the theorems' premises on the input hold on 974; the other 29 are those with size 0 | **HOLDS** | 974 of 1,003; 29 fail, and they are the 29 with size 0. *(Corrected the same day, the read's F1: the script decides the premises the three theorems share, with `unesc_x86j_out`'s `hbyte`. `unesc_p1_x86_value` asks two more of the input, `NoBug` and `(joinS …).length ≤ size` (S2B/X86Up.lean:54-55); they hold on 515 of the 974 (NoBug fails on 366, the length on 151). The pin and the message of 063c7314 say the same as this row did.)* |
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
compared are the ones the theorems speak of. *(Corrected the same day, the read's F4: `start_cells` gives one direction, that the compared cells
are among those `DriverCall` fixes. That they are all of `rep`'s cells follows from the definition of `Live` with σf empty and `layU`'s live set,
not from the lemma.)*

## What the 29 inputs with size 0 are
They are inputs of addendum 1 of `PREDICTIONS-S4-SUDO.md`, with a size below the one sudo's caller computes (`s8`, `s9`, `s18`, …). The C file passes
user_args with `size` cells, so the theorems' `Lu` is 0; `Store.WF` (l2/VIRL2/Store.lean:28) asks every live region for at least one cell. So no
σ meets the premises, and no theorem says anything of these runs. *(Corrected the same day, the read's F3: the word is `BitVec.ofNat 64 Lu`, which
is 0 for Lu = 2^64 · m too; `Placed` (ua + Lu ≤ 2^60) rules those out. Addendum 2 proves it for every store, Lu and layout: `sudo_size0`.)* They are 29 of the 180 runs of SD9 where the fixed C returns NULL: there both fixed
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
- No non-author read yet. *(Read the same day: addendum 2.)*

## Addendum 1: the layout premise at these addresses
Predictions: addendum 1 of `PREDICTIONS-S4-SUDO-START.md`, pinned at d97710dd before any line of it was written.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SSL1 | `layU_ok` green on the three standard axioms, in at most three builds; nothing already in the file changes | **HOLDS** | bf-1208 `saltbuild EXIT=0` at the first build, `[propext, Classical.choice, Quot.sound]`; lines added only, and the layout line is bf-1206's byte for byte |
| SSL2 | a copy whose regions need start only at cb's cell is red at exactly `cb_live` | **HOLDS** | bf-1209 `saltbuild EXIT=1`, 1 error, attempts/SudoStartLayRed.lean:139, the `cb_live` field |

`layU_ok`: for every store whose regions are placed, well formed, hold in-range cells and start at or after fr, run_sudo.c's layout with the
theorems' live set meets `Lay3.Ok`: ENV, STACK, the result buffer, the control block and the live cells are pairwise apart, and the live cells are
separate (`sep_of_layout`). The bound is not tight: a live region may start anywhere above the control block's last byte. **Limit:** that the test's
two-region store is well formed and placed is SST3's script, not a Lean proof; the code premises stay open. *(Corrected the same day, the read's F7:
"not tight" is reasoning by the same omega argument, neither proved nor measured; SSL2's red shows only that cb's own cell fails.)* *(12-22: for the original loop both are closed,
the two-region store and the premises on the code: `p1_ran`, `../RESULTS-S4-SUDO-RAN.md`.)*

## Addendum 2: the non-author read, and its lemmas homed
A non-author read at d316f2b4: **HOLDS WITH CORRECTIONS**, seven findings, all about words; the Lean and both checks hold, both checks re-ran
byte-equal to the committed logs, and eleven mutants of the checks were each caught. Every correction is taken above as a dated note: F1 (SST3's
974 is for the premises the three theorems share; `unesc_p1_x86_value`'s domain is 515), F2 (the stale dated note on `RESULTS-S4-SUDO.md`), F3
(`Placed` beside `Store.WF.pos`), F4 (`start_cells` gives one direction), F5 (three fields of `DriverCall` on no page), F6 below, F7 (an unproved
remark).

**F6.** Several controls are `DriverCall` states of another store: "size one more" is a region of size + 1 cells, and "user_args' cell 0 set to 1"
is another `fu`, which the theorems take. "Wrong start state" here means "not this input's store at `layU`", not "outside every theorem".

Predictions: addendum 2 of `PREDICTIONS-S4-SUDO-START.md`, pinned at d74f0413 before any line was copied.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SSR1 | the read's `no_zero_word`, `sudo_size0`, its `example` applying the three theorems with `layU_ok`, and `layU_hi_stk` green at the first build on the three standard axioms; lines added only; the layout line unchanged | **HOLDS** | bf-1213 `saltbuild EXIT=0`; `no_zero_word` and `sudo_size0` on `[propext, Classical.choice, Quot.sound]`, `layU_hi_stk` on none; 50 lines added, 0 removed; the layout line is bf-1206's byte for byte |

The read's red (`no_zero_word` without `Placed`: one error, omega's counterexample n / 2^64 ≥ 1) was run by the reader, not here.
