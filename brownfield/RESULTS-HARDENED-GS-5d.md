# RESULTS — STATUS-vir row 744 step 5d (pinned d64a680) and 5e (pinned b24abf4): crc32 grounded; every plain headline grounded

Scored by the 176th vir head on local branch `brownfield-layer`. 5d: the pin (d64a680); the edit and the regenerated red
(4519def); ADDENDUM 1 (cff9f34); bf-577 (GREEN); bf-578 (red 8, ABORTED); the log (2d7e804); the censuses at 2d7e804. 5e: the
pin (b24abf4); the red file (5f1d453); ADDENDUM 1 (733d9c7); bf-579.

**`crc32_x86` and `crc32_x86_of_gen` have a closed application, with the main side: the plain x86 list reads 32 GROUNDED, 0
UNGROUNDED, 0 OPEN.** crc = 0, len = 2 on the buffer "a" and a 256-cell region holding zlib's CRC table; the source run's value
is 1,027,557,401, which Python zlib's `crc32(b'a\x00')` also computes (bf-573).

## GS-5d
| id | measured | verdict |
|---|---|---|
| GY1 | `git diff 1a3e8a8 -- Brownfield/S2B/X86WitCr.lean`: only items 1–3; `tools/open_census.py` 0 (index 4,825); `tools/mk_ground5_red.py --check` EQUAL. | **HOLDS** |
| GY2 | bf-577, the FIRST build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all nine `#print axioms` within [propext, Classical.choice, Quot.sound] (`bytesCr_eq` on [propext]); the main side's `#check` block (log lines 4749–4758): one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. Compiled in **767 s**; peak resident **~27.8 GB** (a watch, at 90 s and 104 s). | **HOLDS** |
| GY3 | bf-578 (red 8, the full-copy mutant, audit mode): `lean::memory_exception: excessive memory consumption detected at 'interpreter'`, **saltbuild EXIT=134**, no error line. The audit arm's `lean -M 24000` (saltbuild.sh:669, a ruled default) is below the object's own ~28 GB. | **FALSE AS PINNED** (aborted, not a clean red) |
| GY4 | `harness/headline_apps.py --sha 2d7e804`: plain **32 GROUNDED, 0 UNGROUNDED, 0 OPEN**, 0 GROUNDED-UNLOGGED; against b5c1835 EXACTLY two whole lines change (`crc32_x86` `0 5 0 0 0 UNGROUNDED` → `2 9 0 0 2 GROUNDED`; `crc32_x86_of_gen` `0 0 0 0 0` → `1 2 0 0 1`, GROUNDED); hardened identical (7 / 0). The commits after 2d7e804 add logs, RESULTS and one attempts file only. Outputs: logs/ground-brownfield-x86{,-hardened}-2d7e804.out. | **HOLDS** |
| GY5 | 2 logs (bf-577, bf-578) against the bound 2; the red's repair took a third (bf-579, under 5e). | **HOLDS** (5e outside it) |

## GS-5e (the red that fits the cap)
| id | measured | verdict |
|---|---|---|
| GZ1 | bf-579 (attempts/X86WitCrRedW.lean, importing the built object): `saltbuild EXIT=1`, exactly ONE error (both orders), at **:29:72**, `wordsCrM`'s arm 1 (`decide` proved the proposition false); the control `wordsCrC` raised none. | **HOLDS** |
| GZ2 | 2 s of wall time (15:16:40 → 15:16:42). | **HOLDS** |

## Step 5 overall (GS-5 … 5e)
Six logs on the object (bf-574 red, bf-575 stopped, bf-576 red, bf-577 green, bf-578 red aborted, bf-579 red clean) and two
probes (bf-572, bf-573). Three of the failures were mine to have avoided: a docstring before `set_option … in`, a heavy
decision without the files' standing options, and a full-copy red for an object above the audit cap. The two structural lessons
(a 256-insert map inside a structure literal; per-cell store evaluation in a kernel decision) are carded.
