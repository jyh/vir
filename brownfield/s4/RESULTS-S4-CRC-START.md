# RESULTS — the start state of crc32_z's test is the theorem's (STATUS-vir row 990, its second half)

The predictions are `PREDICTIONS-S4-CRC-START.md`, pinned at 6c48ae4d before any line of the check was written. This page scores them.

**In one line:** on every one of the 693 jobs of crc32_z's test, the registers and the memory that `run_crc.c` sets up are those of `DriverCall`,
the start state of `crc32_x86`, the table's 256 cells among them as the theorem's own list; the layout premise `Lay3.Ok` is proved at run_crc.c's
addresses; and the check names each of fourteen wrong start states.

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

## Limits
- **`DriverCall` and `Lay3.Ok` are all that is checked or proved here.** The code premises (where the code is, its bytes below 2^64, canonical
  addresses, the result buffer's need, the stub's return point) are not: the program changes with crc and len.
- That the test's two-region store is well formed and placed is the script's (SCT3), not a Lean proof.
- The other registers, the flags and the cells outside the two regions are not compared.
- The probe is not the program: that the program is then called in the same state rests on the C file being the same but for the image.
- These are the old direct runs (rows 986, 994, 997). Row 1000's wrapper gives a C caller its own start state.
- The runs are under Rosetta 2, not on an x86-64 processor. No non-author read yet.
