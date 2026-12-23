# RESULTS-OUT-GROUND — STATUS-vir row 810: the six `_out` twins read GROUNDED; the hardened x86 list has none UNGROUNDED or OPEN

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-OUT-GROUND at df01d820.
**4 of 4 HOLD.**

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS | bf-868 (the five OutGround modules, one invocation, ticket P1): `saltbuild EXIT=0`, 0 errors in each order, 0 sorry, each of the five `Built`, 3.7 s from the log's start to its end. The derived OutGroundFj elaborated at the first build |
| P2 | HOLDS | headline_apps.py (vir master e1ec2dcc) at df01d820 on the regenerated list, exit 0: cares_fixed_x86j_out, cares_p1_x86j_out, strlcpy_x86j_out, unesc_b1_x86j_out, unesc_p1_x86j_out and unesc_x86j_out each read **GROUNDED** (logs/headline-apps-810-df01d820.out) |
| P3 | HOLDS | The other 25 rows read as at bd113871: 24 by `diff` of name and verdict, and cares_whole_x86j_out GROUNDED at both |
| P4 | HOLDS | `git diff --diff-filter=MDR --name-only df01d820^ df01d820` printed nothing |

## What stands
- All 31 rows of HEADLINES-BROWNFIELD-X86-HARDENED.tsv (regenerated at 66e7dcf4) read GROUNDED at df01d820: the reading's
  UNGROUNDED and OPEN lines each list 0.
- The six twins had been published since rows 800–804 with no application anywhere. Each is now applied by a library `example`
  at its sibling's closed arguments. That supports the twin generator's claim "binders unchanged" for all six (the build would
  have refused a mismatch).
- The red is row 809's reading at bd113871: the same instrument and list, without these files, gave all six UNGROUNDED.

## Limits
- GROUNDED means a closed application exists (each premise satisfiable at one instance). It is not a closed run for the `_out`
  twins: these examples leave the source run's ∀ as their siblings' examples do.
- The harness reads text: it credits an `example` that writes the name (its module docstring's LIMITS).
