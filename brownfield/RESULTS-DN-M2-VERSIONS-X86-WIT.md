# RESULTS-DN-M2-VERSIONS-X86-WIT — STATUS-vir row 882: the x86 version theorem WITNESSED at D4, both main sides, GROUNDED

Scored 2026-12-07 by the 237th vir head on local branch `brownfield-layer` against PREDICTIONS-DN-M2-VERSIONS-X86-WIT as pinned
(2c58cb1c). Two logs of record (bf-1061 green, bf-1062 red) and two harness readings, after one declared probe (bf-1060).
**6 of 7 HOLD; WW6 FALSE as written** (a prediction defect of mine, below; what it meant to check holds).
**ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdicts
| id | verdict | reading |
|---|---|---|
| WW1 | HOLDS | harness/headline_apps.py (vir master e1ec2dcc) at 2c58cb1c (logs/headline-apps-882-2c58cb1c.out): exit 0; `dn_versions_m2_v112_x86j` **GROUNDED** (m1 lib 2, m2 lib 4); the UNGROUNDED and OPEN verdict lines read 0. tools/headline_verdict_diff.py (logs/headline-verdict-diff-882.out): with the new row excluded, 41 compared, 0 differ, 0 in one reading only; the control without the exclusion, exactly 1 differs, UNGROUNDED → GROUNDED |
| WW2 | HOLDS | bf-1061 (target `Brownfield.S2B.X86VersionsDnM2Wit`, ticket P1): `saltbuild EXIT=0`; errors 0 file-first, 0 error-first, plain 0; 0 `sorry`; 0 timeout/maxHeartbeats; `Built … X86VersionsDnM2Wit (1.2s)`; 08:27:23 to 08:27:25 PST by `date` |
| WW3 | HOLDS | Its own 3 axiom lines (X86VersionsDnM2Wit.lean:48–50): `hWDn` `[propext]`; `dn_versions_m2_v112_x86j_d4` and `dn_versions_m2_v112_x86j_main_d4` `[propext, Classical.choice, Quot.sound]` |
| WW4 | HOLDS | `tools/log_msg.py` at :47 (logs/log-msg-bf-1061-47.out): 1 message; `ResWhy` 0, `ResExit` 0, `∃ mm` 2, `DNS.dnSpec` 2, `dnSpecM2` 0 |
| WW5 | HOLDS | bf-1062 (the red, `hWDn … = false`): `saltbuild EXIT=1`, no abort; exactly 3 errors (3 file-first, 0 error-first, plain 3): **20:67** "Tactic `decide` proved that the proposition … is false", and "Application type mismatch: The argument" at **24:96** and **40:96**, the `hWDn` argument of each application (columns read here, as the pin said) |
| WW6 | **FALSE as written** | `git diff --name-only --diff-filter=MDR 2c58cb1c^..HEAD` lists 1 file, brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv. The PIN itself regenerated that list (declared in its objects section), so a range starting at `<pin>^` cannot read 0. Row 876's G5 predicted exactly that file; I copied the `0 files` form of a pin that modified nothing. What the prediction was meant to check, that no tracked file changed after the pin, holds: `<pin>..HEAD` is empty at scoring, and the working tree modifies no tracked file (only the new logs, untracked). Control: `--diff-filter=A 2c58cb1c^..2c58cb1c` lists 13 |
| WW7 | HOLDS | 3 logs (bf-1060 to bf-1062), inside 1–4 |

**Not predicted, recorded:** tools/footprint_guard.sh took NO sample of bf-1061 (logs/footprint-bf-1061.out: `MAX
footprint_kb=0`): the build ran 1.2 s, shorter than the guard's interval, so the guard was blind there. The probe (the same
declarations) read 159,744 KB over one sample.

## What stands
- **`dn_versions_m2_v112_x86j_main_d4`** (S2B/X86VersionsDnM2Wit.lean). At D4's contents (base 11 bytes at 0x0C000000, dest
  2 cells of 170 at 0x0D000000, `eTyDn 11 4 2` and `eTyDnM2 11 4 2`), the x86-64 code compiled from v1.1.2's `__dn_expand`
  and the code compiled from the agent-written fix M2's both reach `done`, each in its own layout and machine. Their words
  are VRel-related to v1.1.2's spec value. There is no hypothesis and no resource-exit branch.
- So row 881's x86 version theorem is not vacuous: its premises, row 880's domain included, hold together at one instance,
  and it is GROUNDED on the hardened x86 headline list (42 rows, 0 OPEN, 0 UNGROUNDED at 2c58cb1c).
- The two witness modules' twin constants (`S2BDn.aBd`/`S2BDnM2.aBd`, …) needed no bridge: M2's arguments at its twins were
  accepted at v1.1.2's constants by definitional unfolding (the probe, then bf-1061).

## Limits
- ONE instance (D4's contents at moved addresses). The general theorem keeps each x86 statement's hypotheses.
- B1 as assumed above.
