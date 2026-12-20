# PREDICTIONS — the start state of crc32_z's test is the theorem's (STATUS-vir row 990, its second half)

Pinned 2026-12-19, off 688f316e, before any line of the check is written.

**Why.** `run_crc.c` sets the registers and the memory by hand before it calls crc32_z's program (`PREDICTIONS-S4-CRC32.md`, rows 986, 994, 997).
The theorem behind it, `crc32_x86` (S2B/X86Cv.lean:40), asks for `S3.DriverCall L [scaleLay g, 256, scaleLay b, Lb] (scaleMem (σ ⊎ σf)) s` with
`s.rip = base`, where σ is the buffer's region ∗ the table's region and the table's cells are `tl_crc32_cv_crc_table_init` (`hinit`). That the C file
builds it was read, not checked. Row 1000's wrapper now gives a C caller its own start state; these are the old direct runs. The check is the one
`PREDICTIONS-S4-SUDO-START.md` made for sudo, scored there (`RESULTS-S4-SUDO-START.md`), and the layout premise with it.

## The check
`start_crc.c` and `start_crc.py`, as `start_sudo.c` and `start_sudo.py`: the probe in the program's place; for each job of `crc_test.py`, rip, r14,
rbx, r12, rsp, the two bounds, the four words at env0 (the table's address, 256, the buffer's address, Lb) and a canonical word at rsp0; the cells
of the buffer (the job's bytes; a buffer of length 0 is one cell that holds 0, as the C file says, so Lb is the length or 1) and the table's 256
cells, read at the addresses a new Lean file, `s4/CrcStart.lean`, prints, and compared with the job and with the table that Lean prints from
`tl_crc32_cv_crc_table_init` itself (the C file gets its table from `crc_test.py`, which reads the Lean source as text).
`CrcStart.lean` has `start_cells` (under crc32_x86's premises on σ, `hinit` among them, DriverCall fixes every buffer cell to `fb` and every table
cell to the table's entry) and `layC_ok` (`Lay3.Ok` for run_crc.c's layout, for every store whose regions start at or after the table's capability).

## Known when this was pinned
The C file, the statement of `crc32_x86`, the sudo check and its results. A script over `crc_test.jobs()` (no program run): 693 jobs, 12 of length
0, the longest 1,000,000 bytes; 1,512,473 buffer cells (a length 0 counted as one cell) and 177,408 table cells.

## Predictions
- **SCT1.** `start_cells` and `layC_ok` elaborate on the three standard axioms, in at most three builds. One red file, generated from the green one,
  with two changes (a table cell j read as entry j + 1; the regions bounded below by cb's cell, not the table's) has exactly two errors: at
  `start_cells`'s table half and at `layC_ok`'s `cb_live`.
- **SCT2.** All 693 jobs: the 11 fields equal, the word at rsp0 canonical, and all 1,689,881 cells equal.
- **SCT3.** crc32_x86's premises on the input, decided by the script from the job alone, hold on 693 of 693: crc and len in range, len ≤ Lb, a
  buffer region of Lb ≥ 1 cells and a table of 256, placed and apart, every cell in range.
- **SCT4, the controls.** Each of these fourteen wrong start states. The first thirteen on job 25 (`short ones`, crc 0, the bytes ff ff), the last on
  job 0 (length 0). The check names exactly:

| the change | named |
|---|---|
| ENV bound 0 | the word at CB + 16 |
| STACK bound 0 | the word at CB + 24 |
| r12 8 too low | r12 |
| rsp 8 too low | rsp, and the word at rsp0 |
| r14 8 too high | r14 |
| rbx 8 too high | rbx |
| the table's address 8 too high | the word at env0 |
| the table's length 255 | the word at env0 + 8 |
| the buffer's address 8 too high | the word at env0 + 16 |
| the buffer's length one more | the word at env0 + 24 |
| the buffer's cell 0 one more | that cell |
| the table's entry 7 one more | that cell |
| the program placed and entered 4,096 bytes above the base | rip |
| on job 0, the buffer's length passed as 0, not 1 | the word at env0 + 24; and the script's premises then fail for that run |

**Not claimed.** The code premises (the program changes with crc and len). The other registers, the flags, the cells outside the two regions. The
probe is not the program. Rosetta 2.

## Addendum 1: the non-author read's lemmas, homed
Pinned 2026-12-19, off d316f2b4, after the non-author read of row 990 and before any line below
is copied into the tree.

- **SCR1.** `no_zero_word`, `crc_len0` (the fourteenth control's "the premises then fail", for every store and layout), the `example`
  that applies `crc32_x86` with `layC_ok`, and `layC_hi_stk` (by `decide`) elaborate at the first build, on the three standard axioms;
  lines are added only, and the layout and table lines are bf-1211's byte for byte.
