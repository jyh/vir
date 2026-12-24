# PREDICTIONS-S4-SUDO-STEPS: how many instructions sudo's compiled unescape loop takes, against its proved bound (row 1043)

Written 2026-12-21 by the 314th vir head, before the program that counts is run. `unesc_x86j_steps_z` (RESULTS-STEPS-Z-PACKED.md) says at most 19,271 + 19,187 Z steps, Z the bytes that
the k arguments and their NULs occupy. No run was ever compared with it: row 1017's ratios are a Python model's, at the word level. Here the machine code itself is counted.

## How
- **The code:** `s4/image/sudo-fixedj.P.bin`, the hardened fixed loop, the bytes that `s4-sudo.sh` compared with Lean's listing (SD1).
- **The counter:** `s4/steps_sudo.c`, an interpreter of machine code. Its decoder and its rules are the text of `s4/steps_crc.c` (checked by the script, line for line); its memory is `run_sudo.c`'s. One step
  for each instruction, from the entry stub until the return address.
- **The inputs:** `sudo_test.py`'s 1,003, and six long ones: one argument of 200 letters; of 100, 150 and 200 pairs of a backslash and a tab (the model's worst step price is at such a
  backslash); of 200 backslashes; and four arguments of 50 such pairs each.
- **The bound applies** where size is at least 1 (no store has a region of 0 cells). All the inputs have k at least 1.

## Predictions
- **SZ1.** On all 1,009 inputs the interpreter leaves the record that the processor leaves (`run_sudo.c` under Rosetta 2): the verdict, r13, both words of the answer, the room used
  in ENV and on the stack, and every changed cell.
- **SZ2.** No run with size at least 1 takes more than 19,271 + 19,187 Z instructions.
- **SZ3.** The largest share of the bound is between 0.5 and 0.9, and it is reached by an input with backslash pairs. The bound in the buffer's length (row 1017) is never the smaller one.
- **SZ4 (it can fail).** With the rate 19,187 halved, some run is above. With one byte of the code changed, the interpreter stops or leaves other records.

## Addendum 1 (2026-12-21, after a first run that gave no count)
The first run stopped at the first `shl` by a constant ("an unknown instruction at 20000000a7f8"): the byte casts of the hardened loop use `shl` and `sar` by a constant, six of each in the
image, and crc32_z has neither. Two rules are added to the interpreter, on four marked lines; without those lines its decoder and its rules are `steps_crc.c`'s text. After either one the flags are
taken as unknown, and a read of an unknown flag ends the run. SZ1 to SZ4 stand as written; no count had been seen.
