# STATUS-vir row 558: T's `--movechk` probe without copying the continuation — results against PREDICTIONS-T-MOVECHK-DUP (9fa5e00)

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`. The order:
- the predictions 9fa5e00;
- the arm A21 written into the selftest and run RED on the committed T, before the change;
- the change and its measurements, committed with this file.

**T now has `--movechk-join`:** each moving-slot probe is a statement, `letE (ite (o' = 0) (ret 0) (load [cap, o' − 1]; ret 0))
rest`, before ONE copy of the rest. crc32_z_V1's probed term falls from 857,047 B to 22,348 B, and the probes fault exactly where
row 536's do. Off by default: every committed term, `_mc` ones included, is unchanged.

## Scored
| id | result | verdict |
|---|---|---|
| TJ1 | A21 inserted into the committed T (HEAD 9fa5e00's llvm2s1.py, from a scratch mirror) is RED: **26 failures, all A21's** (the flag does not exist there). No other arm fails (logs/t-movechk-join-tj1-red.out). | **HOLDS** |
| TJ2 | Lean file sizes (layer, no-default, name X; logs/t-movechk-join-tj_measure.out): **crc32_z_V1: plain 16,592 B, `--movechk` 857,047 B, `--movechk-join` 22,348 B ≤ 2 × 16,632.** The original crc32_z: plain 19,906, movechk 860,361, join 25,662. **"The original … is the same size" is FALSE as written:** its file is 3,314 B larger in every mode because it carries the 256-cell initializer (row 557), while its term is V1's. The size bound itself holds for both (25,662 ≤ 2 × 19,906). | **HOLDS for V1's bound; its second sentence FALSE as written** |
| TJ3 | A21 (selftest GREEN): on the three A18 fixtures in all 8 modes, the join's outcome equals movechk's (the same done value, or stuck at the same probe fault). CT4 under the join (a scratch copy of crc32_interp_check.py with `movechk=True` replaced by `movechk_join=True`, one replacement): **252 runs, 252 equal to the bitwise reference.** | **HOLDS** |
| TJ4 | The full selftest is GREEN (0 arms failed). `diff_t_versions.py <HEAD's T> <new T> --wide`: 656 runs, 0 differ. The 15 plants (crc32_z, crc32_z_V1, the 8 object-SUDO files, the 5 probes/sudo files) each give 0 differ. | **HOLDS** |
| TJ5 | llvm2s1.py +55/−2, A21's 40 lines included, so about 15 for the change: the flag, the emission, the info key and the header line. ≤ 30. | **HOLDS** |

**The arm can fail (backward red, beyond the predictions):** a mutant T whose join returns `rest` alone, so its probe is dropped,
reds A21 **16 times, with 0 other failures** (logs/t-movechk-join-tjmut-selftest.out). Those are the fixture-modes where a probe
faults and the mutant does not.

## Limits
- The join term's Lean side is row 561: the stepper meets a `letE` whose bound term is an `ite`, which T already emits elsewhere
  (:605). The term is checked by T's interpreter here, not proved.
- The equivalence with row 536's probe is by outcome on the A18 fixtures and the CT4 cases, not by proof.
