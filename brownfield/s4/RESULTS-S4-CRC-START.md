# RESULTS — the start state of crc32_z's test is the theorem's (STATUS-vir row 990, its second half)

The predictions are `PREDICTIONS-S4-CRC-START.md`, pinned at 6c48ae4d before any line of the check was written. This page scores them.

**In one line:** on every one of the 693 jobs of crc32_z's test, the registers and the memory that `run_crc.c` sets up are those of `DriverCall`,
the start state of `crc32_x86`, the table's 256 cells among them as the theorem's own list; the layout premise `Lay3.Ok` is proved at run_crc.c's
addresses; and the check names each of fourteen wrong start states. *(Corrected the same day, after the non-author read, its F5 and F6: "those of
`DriverCall`" means its nine fields that the machine holds; `stopped` is the model's flag, and `hi` and `stk` are arithmetic on the layout, proved
since addendum 1 (`layC_hi_stk`). And some controls are `DriverCall` states of another store (the buffer's length one more still meets the
premises, as the check prints): "wrong" means "not this job's store at `layC`".)*

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SCT1 | `start_cells` and `layC_ok` green on the three standard axioms, in at most three builds; the red file has exactly two errors, at `start_cells`'s table half and at `cb_live` | **HOLDS** | green at the second build, bf-1211 `saltbuild EXIT=0`, both `[propext, Classical.choice, Quot.sound]`; the first, bf-1210, lacked an import (`regionAt_right_cell`). The red file, bf-1212, `saltbuild EXIT=1`, 2 errors: attempts/CrcStartRed.lean:47 (the table half's `exact`) and :144 (`cb_live`) |
| SCT2 | 693 jobs: 11 fields equal, a canonical word at rsp0, 1,689,881 cells equal | **HOLDS** | 693 of 693 |
| SCT3 | crc32_x86's premises on the job hold on 693 of 693 | **HOLDS** | 693 of 693 |
| SCT4 | each of fourteen wrong start states is named, and nothing else is | **HOLDS** | fourteen of fourteen; on job 0 with the length word 0, the premises fail for that run, as predicted |

**Run it again:** from `brownfield/`, `SALTBUILD=… ./logged-build.sh NAME s4/CrcStart.lean`, then `python3 -B s4/start_crc.py logs/NAME.log WORK`,
5.1 seconds. The runs of record are bf-1211 and `s4/logs/s4cs-001.log`.

## How it looks
As `RESULTS-S4-SUDO-START.md`: `run_crc.c` compiled unchanged but for one macro, the 37-byte probe in the program's place, the cells read at the
addresses Lean prints. The table that the C file gets is `crc_test.py`'s, which reads the Lean source as text; the table it is compared with is the
one Lean prints from `tl_crc32_cv_crc_table_init` itself, so the two readings of the table agree on all 256 entries in every job. `start_cells` says
that under crc32_x86's premises on σ, `hinit` among them, `DriverCall` fixes every buffer cell to `fb` and every table cell to the table's entry.
`layC_ok`: for every store whose regions are placed, well formed, hold in-range cells and start at or after the table's capability, run_crc.c's
layout with the theorem's live set meets `Lay3.Ok`.

**Unlike sudo's runner,** `run_crc.c` passes a buffer of length 0 as one cell that holds 0, so its 12 jobs of length 0 meet the premises (`Store.WF`
asks every region for a cell). The fourteenth control passes the length word 0 on such a job: the check names that word, and the premises then fail.
*(Corrected the same day, the read's F3: the word 0 is also a length of 2^64 · m cells, which `Placed` rules out beside `Store.WF.pos`; addendum
1 proves it for every store and layout, `crc_len0`.)*

## Limits
- **`DriverCall` and `Lay3.Ok` are all that is checked or proved here.** The code premises (where the code is, its bytes below 2^64, canonical
  addresses, the result buffer's need, the stub's return point) are not: the program changes with crc and len.
- That the test's two-region store is well formed and placed is the script's (SCT3), not a Lean proof.
- The other registers, the flags and the cells outside the two regions are not compared.
- The probe is not the program: that the program is then called in the same state rests on the C file being the same but for the image.
- These are the old direct runs (rows 986, 994, 997). Row 1000's wrapper gives a C caller its own start state.
- The runs are under Rosetta 2, not on an x86-64 processor. No non-author read yet. *(Read the same day: addendum 1.)*

## Addendum 1: the non-author read, and its lemmas homed
A non-author read of row 990 at d316f2b4: **HOLDS WITH CORRECTIONS**; on this page F3, F5 and F6, taken above as dated notes. The read re-ran
`start_crc.py` byte-equal to `s4cs-001.log`, and its mutants of the check (the probe never called, the table's entry 7 changed on the C side, the
length-0 cell set to 5, among others) were each caught. It applied `crc32_x86` with `layC_ok` in Lean.

Predictions: addendum 1 of `PREDICTIONS-S4-CRC-START.md`, pinned at d74f0413 before any line was copied.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SCR1 | the read's `no_zero_word`, `crc_len0`, its `example` applying `crc32_x86` with `layC_ok`, and `layC_hi_stk` green at the first build on the three standard axioms; lines added only; the layout and table lines unchanged | **HOLDS** | bf-1214 `saltbuild EXIT=0`; `no_zero_word` and `crc_len0` on `[propext, Classical.choice, Quot.sound]`, `layC_hi_stk` on none; 42 lines added, 0 removed; the layout and table lines are bf-1211's byte for byte |
