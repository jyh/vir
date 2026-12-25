# RESULTS — STATUS-vir row 780 (third program): strlcpy's native census and its x86-64 TEST ORACLE (pinned b3200c5)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the TIE and census counts (a scratch script, no
build) and the pin with its tool and harness (b3200c5, before any build); the ONE run, logs/oracle-strlcpy-x86.out (96387b0).

**On all 1,008 cases, strlcpy returns the L that `strlcpy_x86j` and `strlcpy_x86j_of_gen` prove our compiled code returns, on
arm64 and as clang's x86-64 code under Rosetta at -O0 and -O2, with no ASan report** (src and dst blocks exactly their sizes).

| id | measured (logs/oracle-strlcpy-x86.out) | verdict |
|---|---|---|
| OL0 | "TIE: the conclusion 1 time(s) in X86Svj.lean and 1 in X86GenCSj.lean; the NUL premises 1 time(s) in X86Svj.lean"; "census: 1008 cases; domain violations 0". | **HOLDS** |
| OL1 | Three builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable arm64" (N), "Mach-O 64-bit executable x86_64" (A, B). | **HOLDS** |
| OL2 | N, A and B: "1008 of 1008 cases return the proved L; ASan reports 0; rc 0". | **HOLDS** |
| OL3 | N, A and B: the spec mutant "differs from this run on 344 of 1008 cases". | **HOLDS** |
| OL4 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR b3200c5^..96387b0` lists 0; with `A`, the 4 new files (the control). | **HOLDS** |

**5 of 5 HOLD.**

## Row 780 whole, and the oracle whole
- Row 780's three programs (adler 6/6, sum_copy 5/5, strlcpy 5/5) each got a first native census and ran it on arm64 and x86-64.
- With rows 777–779: **all 23 hardened x86 headline theorems now have a test-oracle arm**: clang's x86-64 code for the same C,
  at -O0 (with ASan) and -O2, under Rosetta, returns the value each theorem proves our compiled code returns, on every in-domain
  case of each census (crc32 1,025; c-ares 5,471 names × 3 versions; sudo 60,605 cases × 3 versions; adler 1,020; sum_copy 260;
  strlcpy 1,008).
- What it is not: the equivalence edge (no simulation; finite inputs), and Rosetta is a translator, not an x86-64 processor. The
  TIE for sum_copy and strlcpy is textual (the anchored Lean text), weaker than adler's and crc32's (native outputs written into the
  Lean file; a constant read from it). strlcpy's dst bytes are not compared: the theorems state the return only.
