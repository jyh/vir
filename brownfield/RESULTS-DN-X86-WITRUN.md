# RESULTS-DN-X86-WITRUN — STATUS-vir row 856, step R: musl's source run in the kernel, and its two x86 statements CLOSED

Scored 2026-12-07 by the 218th vir head against PREDICTIONS-DN-X86-WITRUN as pinned (94813bad). Two logs of record, bf-989
(green) and bf-990 (red), after one declared probe (bf-988). **All seven predictions HOLD.** **ASSUMED (B1, T's ONE-REGION rule),
with every result:** end and src are offsets into base's region within its length.

## Verdict
- **musl's two x86 statements are CLOSED at one instance** (Brownfield/S2B/X86WitDnRun.lean, namespace `Brownfield.WRDnK`):
  `dn_x86j_value_closed_d4` and `dn_x86j_out_closed_d4` have no hypothesis left. So the premises of X1 and X2 can all hold at
  once: neither is vacuous. The instance is S1b's D4 contents at placed addresses (base 11 bytes at 0x0C000000, dest 2 cells of
  170 at 0x0D000000), `eTyDn 11 4 2`, CodeDn's code facts, X86WitDn's layout and machine.
- **The source run is one kernel decision:** `endB (run₂ 650 cfgDn) = true` by `decide +kernel` (step M's interpreter counted
  575 steps to the `ret`). X86WitW4Run's generic `of_endB`, imported and not copied, turns it into the run's end and its value.
- **It is cheap:** X86WitDnRun built in 8.2 s at a peak footprint of 2.7 GB. W's run (805 steps) took 12 s at 3.9 GB; the c-ares
  whole's (1,789 steps) about 69 s at about 22 GB.
- What each closed statement says is still a DISJUNCTION: the x86 run reaches `done` with the related words (and, for `out`,
  base and dest read back), OR it takes a resource exit. Removing the resource-exit branch is the optional walk (step A).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| R1 | bf-989 `Brownfield.S2B.X86WitDnRun` under tools/footprint_guard.sh: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.S2B.X86WitDnRun (8.2s)` | **HOLDS** |
| R2 | bf-989's own axiom lines (X86WitDnRun.lean:47–49, `WRDnK` in each), exactly three: `endDn`, `dn_x86j_value_closed_d4`, `dn_x86j_out_closed_d4`, each `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| R3 | peak footprint 2,725,888 KB (2.7 GB) over two samples (logs/footprint-bf-989.out), under 8 GB | **HOLDS** |
| R4 | bf-990 `attempts/X86WitDnRunRed.lean`, after bf-989: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **26:51**, "Tactic `decide` proved that the proposition `endB (run₂ NDn cfgDn) = true` is false". No abort | **HOLDS** |
| R5 | `git diff --name-only --diff-filter=MDR 94813bad^..94813bad`: 0 files (control: `--diff-filter=A` lists 10 added files); the working tree modifies none since | **HOLDS** |
| R6 | 3 logs for step R: bf-988 (the probe), bf-989, bf-990. The price said 2–4 | **HOLDS** |
| R7 | A fresh regeneration into scratch, `--probe` then `--promote logs/bf-988.log`: 3 of 3 `cmp` 0 | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c sorry` on each, beside its `saltbuild EXIT=` line. None of the three logs carries a home-directory path. bf-989 carries
two warnings from X86WitDnRun.lean, the two `def`s' "is a proposition; use `theorem`" (41:0, 42:0), as X86WitUwRun's do.

## The witness so far (PRICE-MUSL-DN-X86-WITNESS: M 1–2, C 2–3, B 3–5, R 2–4)
M 1 log (bf-979), C 3 (bf-980..982), B 5 (bf-983..987, one a generator slip), R 3 (bf-988..990): **12 logs**, against 8–14 for
these four steps.

## Limits
- ilen15 is x86lean's coarse length model, as in every witness here. One instance; the parametric statements keep their premises.
- **Closed is not grounded.** harness/headline_apps.py grounds a listed theorem only through a library `example` that applies
  it; a closed `def` grounds nothing (a seat card). Step G regenerates the hardened headline list at a sha before
  the ground (both musl rows OPEN) and at the ground's sha (both GROUNDED).
