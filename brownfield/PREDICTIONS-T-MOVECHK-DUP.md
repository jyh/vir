# STATUS-vir row 558: T's `--movechk` probe without copying the continuation — predictions, pinned BEFORE any change to T

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`, after row 557 (RESULTS-T-GLOBAL 5764ab8). **When this
file is committed:** T's movechk probe is row 536's: at a store into a moving slot it emits `ite (o' = 0) rest (load [cap, o' − 1];
rest)`, so the continuation `rest` is COPIED. crc32_z_V1's while.body has 8 `*buf++`, so its movechk term is 855,962 B against 16,632
B without movechk (row 555's finding).

## The change (the design under test)
- A new flag, `movechk_join` (CLI `--movechk-join`, which implies movechk), emits the probe as a statement BEFORE one copy of the
  rest: `letE (ite (o' = 0) (ret 0) (load [cap, o' − 1]; ret 0)) rest`. The probe's value is never read. It faults exactly where
  row 536's probe faults.
- **Off by default.** `--movechk` alone, and every other mode, are unchanged. So every committed `_mc` term and its proof stand.

## Predictions
| id | prediction |
|---|---|
| TJ1 | **Red first:** a selftest arm A21, written and run before the change, is RED on the committed T. |
| TJ2 | With `--movechk-join`, crc32_z_V1's layer term is **at most 2 × 16,632 B** (the non-movechk term), against 855,962 B with `--movechk`. The original crc32_z (row 557's rule) is the same size. |
| TJ3 | **The same behaviour as row 536's probe:** on every A18 fixture and every mode, T's interpreter gives the same outcome under `movechk_join` as under `movechk`: done with the same value, or stuck at the same probe fault. On crc32_z_V1, it gives the bitwise reference on 252/252 (row 553's CT4 cases). |
| TJ4 | **Nothing else moves:** without the flag, every output is byte-identical. diff_t_versions --wide gives 0 differ, the sudo and crc32 plants give 0 differ, and the full selftest stays GREEN. |
| TJ5 | ≤ 30 lines changed in llvm2s1.py for the change itself, plus the arm. |

**What would show this file wrong:** a join term that faults where the copy term does not, or the reverse; a changed default output;
a row edited after T's change is committed.
