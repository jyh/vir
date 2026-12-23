# PREDICTIONS — STATUS-vir row 744 step 5e: a red for the crc32 witness that fits the audit cap

Pinned 2026-12-05 by the 176th vir head on local branch `brownfield-layer`, BEFORE attempts/X86WitCrRedW.lean exists. GS-5d is
not edited; RESULTS-HARDENED-GS-5d scores it (its red 8 aborted).

## What happened (measured)
- **bf-577** (X86WitCr at cff9f34): GREEN, compiled in 767 s, peak resident ~27.8 GB (the watch's sample at 90 s; it read the
  same at 104 s).
- **bf-578** (red 8, attempts/X86WitCrMutL.lean, a full copy of the object, audit mode): `libc++abi: terminating due to uncaught
  exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter'`, **saltbuild EXIT=134**, no
  error line. The audit arm runs `lean -M 24000` (saltbuild.sh:669, the default the Captain raised from 12000 on 8/9); the
  object's own elaboration needs ~28 GB, so NO full-copy mutant of it can fail cleanly under the cap. Raising the cap past a
  ruled default is not mine to choose on a red.

## The object
attempts/X86WitCrRedW.lean IMPORTS the built Brownfield.S2B.X86WitCr and states, about the object's OWN machine `cpuCr`, the
driver's argument words twice, each by `driverCall_cr`'s `words` proof text: `wordsCrC` with the words as the object writes them
([scaleLay gTCr, 256, scaleLay p0Z, 2], the CONTROL, green) and `wordsCrM` with the table length claimed as **255** (the RED).

## Predictions
| id | prediction |
|---|---|
| GZ1 | One audit build: `saltbuild EXIT=1` (not 134), exactly ONE error in both orders, at the `decide` of `wordsCrM`'s `| 1, _` arm (line:column in ADDENDUM 1); `wordsCrC` raises none. |
| GZ2 | The build takes under 5 minutes (it elaborates two small theorems over the imported object). |

## What would show this file wrong
an error in `wordsCrC`; an error anywhere but `wordsCrM`'s arm 1, or more than one; an abort.

## ADDENDUM 1 — the site (2026-12-05 15:16 PST, at 5f1d453, before the build)
- The red's site, from the committed file (awk: the `| 1, _ =>` line after `theorem wordsCrM`, codepoint column of `decide`;
  the line is ASCII before it): attempts/X86WitCrRedW.lean **:29:72**.
