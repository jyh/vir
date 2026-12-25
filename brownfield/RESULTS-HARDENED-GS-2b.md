# RESULTS — STATUS-vir row 744 step 2b: X86WitSfG's byte bound split, its red clean (pinned d963ce8)

Scored by the 176th vir head on local branch `brownfield-layer`. The order: the pin with its red generator (d963ce8); the edit
and red 3′, committed before any build (607bf74); ADDENDUM 1, GB1 and the site; bf-562 (green); bf-563 (the red); the logs
(0c14b48); the censuses at 0c14b48.

**The S3.B.compile_x86 witness's code fact now fails cleanly when falsified.** `bytesSk_eq` states the checked program's
byte count exactly (68,095, by `decide +kernel`), and `bytesSk_lt` takes its bound by `rw` and a small `decide`; red 3′, the
same bound falsified (2 ^ 16), is one error at the small decision, where red 3 (the one-step form) aborted the process.

| id | measured | verdict |
|---|---|---|
| GB1 | `git diff 6d5efab -- Brownfield/S2B/X86WitSfG.lean`: `bytesSk_lt`'s proof changed to `rw [bytesSk_eq]; decide`, `bytesSk_eq` added under the two `set_option` lines, one `#print axioms` line added; nothing else. `tools/mk_ground2b_red.py --check` EQUAL. | **HOLDS** |
| GB2 | bf-562, the FIRST build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `bytesSk_eq` and `bytesSk_lt` on [propext]. | **HOLDS** |
| GB3 | bf-563: `saltbuild EXIT=1` (no `Stack overflow`), exactly ONE error, at **:50:19**, the small `decide` ("proved that the proposition … is false"), as pinned in ADDENDUM 1. | **HOLDS** |
| GB4 | `harness/headline_apps.py --sha 0c14b48`: plain **20 / 12 / 0**, hardened **7 / 0 / 0**, no verdict moved. But the plain table is NOT the same as 6d5efab's: `compile_x86` and `compile_x86_proved` each read `red m1` +2 (2 → 4, 4 → 6), the two applications in the new red file attempts/X86WitSfGMutB2.lean. The pin said "the same tables" and did not count its own red file. | **FALSE AS WRITTEN** (figures and verdicts HOLD) |
| GB5 | 2 logs (bf-562, bf-563) against the bound 3. | **HOLDS** |

**4 of 5 HOLD; GB4 is false as written in one column of two rows (a red file's own applications, uncounted by the pin).**

Outputs: logs/ground-brownfield-x86{,-hardened}-0c14b48.out.
