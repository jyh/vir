# RESULTS-UNESC-W-X86-WITRUN — STATUS-vir row 830 step R: the W twin's source run in the kernel, and its four x86 statements CLOSED at one instance

Scored 2026-12-06 by the 203rd vir head against PREDICTIONS-UNESC-W-X86-WITRUN as pinned (8d74d37c). Two logs of record, bf-934
(green) and bf-935 (red), after one declared probe (bf-933). **All six predictions HOLD.**

**DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS, not addresses, at x86
too, so the program is not byte-for-byte sudo's caller.

## Verdict
- **The W twin's four x86 statements are CLOSED at ts = [1, 2], s1 = "a", s2 = "b"** (Brownfield/S2B/X86WitUwRun.lean,
  namespace `Brownfield.WRUwK`): `unesc_w_x86j_value_closed_u4`, `unesc_w_x86j_out_closed_u4`,
  `unesc_w_x86j_value_code_closed_u4` and `unesc_w_x86j_out_code_closed_u4` have no hypothesis left. So the premises of X1, X2
  and the two `_code` statements can all hold at once: none of the four is vacuous.
- **The source run is one kernel decision:** `endB (run₂ 900 cfgUw) = true` by `decide +kernel` (step M's interpreter counted
  805 steps to the `ret`). X86WitW4Run's generic `of_endB`, imported and not copied, turns it into the run's end and its value.
- **It is cheap:** X86WitUwRun built in 12 s at a peak footprint of 3.9 GB. The c-ares whole's run fact (1,789 steps over a
  term 4.7 times larger) took about 69 s at about 22 GB.
- What each closed statement says is still a DISJUNCTION: the x86 run reaches `done` with the related words (and, for the
  `out` pair, the four regions read back), OR it takes a resource exit. Removing the resource-exit branch is the optional walk
  (step A), as it was for the c-ares whole.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| R1 | bf-934 `Brownfield.S2B.X86WitUwRun` under tools/footprint_guard.sh: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 lines naming a timeout or heartbeats; `Built Brownfield.S2B.X86WitUwRun (12s)`; 14.3 s for the whole log | **HOLDS** |
| R2 | bf-934's 5 own axiom lines (`WRUwK` named in each): `endUw` and the four closed statements, each `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| R3 | peak footprint 3,934,208 KB (3.9 GB) over three samples (logs/footprint-bf-934.out), under 8 GB | **HOLDS** |
| R4 | bf-935 `attempts/X86WitUwRunRed.lean`, after bf-934: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **26:51**, "Tactic `decide` proved that the proposition `endB (run₂ NUw cfgUw) = true` is false". No abort; 2.9 s | **HOLDS** |
| R5 | `git diff --diff-filter=MDR --name-only 8d74d37c^ 8d74d37c` printed nothing | **HOLDS** |
| R6 | 3 logs for step R: bf-933 (the probe), bf-934, bf-935. The price said 2 to 4 | **HOLDS** |

## Limits
- ilen15 is x86lean's coarse length model: every non-branch instruction counts as 15 bytes, as in every witness here.
- **Closed is not grounded.** harness/headline_apps.py grounds a listed theorem only through a library `example` that applies
  it; a closed `def` grounds nothing (a seat card). Step G regenerates the hardened headline list at a sha
  before the ground (the four W rows OPEN) and at the ground's sha (all four GROUNDED).
- One instance. It takes both tag arms of the dispatch and no escape; an escape (`s1 = "\\a"`) is a second instance.
