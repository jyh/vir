# RESULTS — STATUS-vir row 780 (first program): adler32's native census and its x86-64 TEST ORACLE (pinned c5d94e2)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the TIE and the census counts (a scratch script, no
build) and the pin with its tool (c5d94e2, before any build); the tool's ONE run, logs/oracle-adler-x86.out (6290885). No Lean.

**On all 1,020 in-domain cases, zlib's adler32_z returns `adlerVal`, the value `adler_x86j` proves our compiled code returns: on
arm64 (adler's first native census beyond VA1's four inputs) and as clang's x86-64 code under Rosetta at -O0 and -O2.** The
Python spec is tied to AdlerSpec.lean's own bytes (its four `example` lines, parsed from the file, all hold of it).

| id | measured (logs/oracle-adler-x86.out) | verdict |
|---|---|---|
| OD0 | "TIE: 4 example line(s) parsed from AdlerSpec.lean; ALL HOLD". | **HOLDS** |
| OD1 | Three builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable arm64" (N), "Mach-O 64-bit executable x86_64" (A, B). | **HOLDS** |
| OD2 | N, A and B: "1020 of 1020 in-domain cases equal to the proved value (adlerVal); ASan reports 0; rc 0". | **HOLDS** |
| OD3 | Off the domain, at N, A and B alike: "4 of 5 equal adlerVal" (at most 4, as pinned; the fifth is VA1's case (ii)). | **HOLDS** |
| OD4 | N, A and B: the spec mutant "differs from this run on 678 of 1020 in-domain cases". | **HOLDS** |
| OD5 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR c5d94e2^..6290885` lists 0; with `A`, the 3 new files (the control). | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- PROVED at x86 and compared: the checksum `adler_x86j` returns (`adlerVal`, the whole return value), on every in-domain case.
- The domain matters and the run shows why: off it (len 1 with an invalid b0), the C and the spec disagree on 1 of 5 cases, the
  disagreement AdlerSpec.lean's VA1 recorded as "Add. 1's red"; `adler_x86j`'s premise `hb0` excludes exactly that shape.
- With rows 777–779: **20 of the 23 hardened x86 headline theorems** have an oracle arm (crc32 2, c-ares 8, sudo 9, adler 1);
  strlcpy (2) and sum_copy (1) remain (row 780's next programs). Not the equivalence edge; Rosetta is a translator.
