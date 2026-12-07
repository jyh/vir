# RESULTS-UNESC-W-X86-MAIN — STATUS-vir row 831 step A: the W twin's four x86 statements reach `done` at one instance (no hypothesis, no resource exit)

Scored 2026-12-06 by the 204th vir head on local branch `brownfield-layer` against PREDICTIONS-UNESC-W-X86-MAIN as pinned
(de549418). Two logs of record, bf-939 (green) and bf-940 (red), after two declared probes (bf-937, bf-938). **5 of 5 HOLD.**

**DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS, not addresses, at x86
too, so the program is not byte-for-byte sudo's caller.

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS | bf-939 (target `Brownfield.S2B.X86WitUwMain`, ticket P1): `saltbuild EXIT=0`, 0 errors in each order, 0 sorry, 0 timeout or maxHeartbeats lines, `Built Brownfield.S2B.X86WitUwMain (2.9s)`; 17:40:07 to 17:40:14 by `date` around the call |
| P2 | HOLDS | Its own 5 axiom lines (X86WitUwMain.lean:42–46: `okUw` and the four `…_main_u4`), each `[propext, Classical.choice, Quot.sound]` |
| P3 | HOLDS | logs/footprint-bf-939.out: 1 sample (382 MB), `MAX footprint_kb=391168`, no STOPPED line |
| P4 | HOLDS | bf-940 (the red, fuel 1): `saltbuild EXIT=1`; one error by the union of both orders (1 file-first, 0 error-first; plain `grep -c error` 1), at **24:72**: `decide` proved `okRun layUw (lower2T Γuw eTyUw []).2 1 s0Uw = true` false. A clean failure, no abort. The same count shape as the reds of rows 811 (bf-873) and 830 (bf-935) |
| P5 | HOLDS | `git diff --diff-filter=MDR --name-only de549418^ de549418` printed nothing (12 files added) |

## What stands
- **`unesc_w_x86j_value_main_u4`**: at ts = [1, 2], s1 = "a", s2 = "b" (NewArgv 0, 1, 2, 0; call 4 cells of 0; s1 97, 0; s2 98,
  0), there is a step count at which the x86-64 code compiled from sudo set_cmnd's FIXED W twin reaches a state R3-related to the
  word run's `done`, whose words are VRel-related to the source run's value. There is no hypothesis and no resource-exit branch.
  **`unesc_w_x86j_out_main_u4`** says the same together with the output bytes; the two `_code` main sides say the same for the
  `_code` statements.
- The walk (872 word steps) is decided by the kernel at fuel 1000 in a 2.9 s module build at about 0.4 GB. The source run (805
  steps, row 830 step R) took 12 s at 3.9 GB.
- The price (PRICE-UNESC-W-X86-WITNESS, step A) said 2–5 logs; step A took 4 (bf-937 to bf-940), none spent on a slip.

## Limits
- ONE instance. The parametric statements keep their premises.
- The tag deviation declared above.
- **A tool limit found while preparing the pin (not changed in this row):** tools/open_census.py reads only the first line of an
  `open` command, so row 811's census of X86WitW4Main (9 opens listed of 11) did not cover `Brownfield.WRD` and
  `Brownfield.WR4K`. X86WitUwMain puts them in a second `open` command and its census lists all 11.

## ADDENDUM 1 (2026-12-06, the 204th vir head, STATUS-vir row 832)
- The tool limit in "Limits" above is FIXED at row 832: open_census.py now reads an `open`'s indented continuation lines
  (selftest 8/8, red first at 5/7; logs/open-census-selftest-832-red.out and -832.out). The re-census over 1,034 .lean files
  (logs/open-census-recensus-832.out) found 6 whose opens read differently and 0 COLLIDES or SHADOWED among them.
