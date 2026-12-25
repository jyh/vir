# RESULTS — STATUS-vir row 780 (second program): sum_copy's native census and its x86-64 TEST ORACLE (pinned 4ed7cdb)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the TIE and census counts (a scratch script, no
build) and the pin with its tool and harness (4ed7cdb, before any build); the ONE run, logs/oracle-sumcopy-x86.out (1a3524e).

**On all 260 cases, sum_copy returns the value `sumcopy_x86j` proves our compiled code returns, on arm64 and as clang's x86-64
code under Rosetta at -O0 and -O2, with no ASan report** (the source block exactly as long as the clamped count, or 16).

| id | measured (logs/oracle-sumcopy-x86.out) | verdict |
|---|---|---|
| OM0 | "TIE: X86Sfj.lean names 'valOf (b32 (sumTo f p (min n 16)))' 1 time(s); Green.lean holds sumN's definition 1 time(s) and sumTo's 1 time(s)". | **HOLDS** |
| OM1 | Three builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable arm64" (N), "Mach-O 64-bit executable x86_64" (A, B). | **HOLDS** |
| OM2 | N, A and B: "260 of 260 cases equal to the proved value (b32 (sumTo f p (min n 16))); ASan reports 0; rc 0". | **HOLDS** |
| OM3 | N, A and B: the spec mutant "differs from this run on 56 of 260 cases". | **HOLDS** |
| OM4 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR 4ed7cdb^..1a3524e` lists 0; with `A`, the 4 new files (the control). | **HOLDS** |

**5 of 5 HOLD.**

## What it says, and what it does not
- PROVED at x86 and compared: the whole return value of `sumcopy_x86j`. With rows 777–779 and adler: **21 of the 23 hardened x86
  headline theorems** have an oracle arm; strlcpy's two remain (row 780's last program).
- The TIE here is textual (the spec is the anchored Lean text, checked present exactly once), weaker than adler's, whose Lean file
  carries examples transcribed from a native run. Not the equivalence edge; Rosetta is a translator.
