# RESULTS-HEADLINE-WHOLE-GROUND — STATUS-vir row 809: the whole of c-ares's two x86 statements read GROUNDED

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-HEADLINE-WHOLE-GROUND at bd113871.
**5 of 5 HOLD.** Instrument: vir master's harness/headline_apps.py at e1ec2dcc, `--repo <this worktree> --sha S --list
brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv` (the regenerated list). Readings: logs/headline-apps-809-<S>.out.

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS | S = 66e7dcf4: exit 0. `cares_whole_x86j_value` (lib m1 1, lib m2 7, red m1 3) and `cares_whole_x86j_out` (lib m1 1, lib m2 4, red m1 3) each read **OPEN**: "a chain leaves this list" |
| P2 | HOLDS | S = bd113871: exit 0. `cares_whole_x86j_value` (lib m1 2, lib m2 9) and `cares_whole_x86j_out` (lib m1 2, lib m2 6) each read **GROUNDED** |
| P3 | HOLDS | The other 29 rows' verdicts are identical at both shas (`diff` of name and verdict, empty) |
| P4 | HOLDS | bf-867 (target `Brownfield.S2B.X86WitW4Ground`): `saltbuild EXIT=0`, 0 errors in each order, 0 sorry, `Built`, 35.5 s from the log's start to its end |
| P5 | HOLDS | The pin commit modifies exactly one existing file, the list |

## FINDING: six published `_out` theorems are UNGROUNDED
The list's regeneration added six `_out` twins (rows 800–804, made by tools/mk_x86_out_gen.py) that it had not held:
`cares_fixed_x86j_out`, `cares_p1_x86j_out`, `strlcpy_x86j_out`, `unesc_b1_x86j_out`, `unesc_p1_x86j_out`, `unesc_x86j_out`.
At both shas each reads **UNGROUNDED**, with no application at all (library or probes), named only in library comments or
docstrings. That is the shape a seat card records: ten driver theorems were vacuous for 18 days.
Each twin's sibling (cares_fixed/cares_p1/unesc_b1/unesc_p1 `_value`, strlcpy_x86j, unesc_x86j) reads GROUNDED at bd113871,
so the ground for each is probably one `example` with the sibling's arguments. That is unmeasured. It goes to STATUS row 810.

## What stands
The harness, at a pinned sha, reads the whole of c-ares's two x86 statements GROUNDED through two library `example`s with no
hypothesis (X86WitW4Ground), at the instance of row 807. With the ground removed (66e7dcf4), the same instrument reads OPEN.
