# RESULTS — STATUS-vir row 779: the bottom edge as a TEST ORACLE, the sudo arm (pinned 3ecdeb9)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the population-derived counts (a scratch script, no
build) and the pin with its tool (3ecdeb9, before any run); the tool's ONE run, logs/oracle-sudo-x86.out (15f0117). No Lean.

**For sudo's unescape_packed, 1.9.5p1 (p1), 1.9.5p2 (p2) and the agent fix B1, clang's x86-64 code returns, on every case of
both populations inside each theorem's domain, the tag our x86 theorems prove our code returns, and writes spec's bytes.** Six
`-arch x86_64` builds (each version with ASan at -O0 and at -O2), under Rosetta, 60,605 cases each.

| id | measured (logs/oracle-sudo-x86.out) | verdict |
|---|---|---|
| OS1 | All six builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable x86_64" for each. | **HOLDS** |
| OS2 | The return tag = the proved tag: p1 "16382 of 16382" (A and B); p2 "40403 of 40403" (A), "20202 of 20202" (B); B1 "20202 of 20202" (A and B); at both builds. | **HOLDS** |
| OS3 | The user_args bytes = spec on the same cases, the same counts, at both builds. | **HOLDS** |
| OS4 | p1 and p2 against the arm64-scored model: "0 disagreement(s) of 40403" (A), "0 disagreement(s) of 20202" (B), at both builds. | **HOLDS** |
| OS5 | B1 off its domain: A "20201 cases: [('FAULT', 20201)]"; B "0 cases"; at both builds. | **HOLDS** |
| OS6 | p1 against p2's proved tag: "differ on 24021 (the model predicts 24021)" (A), "differ on 2019 (the model predicts 2019)" (B), at both builds. | **HOLDS** |
| OS7 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR 3ecdeb9^..15f0117` lists 0; with `A`, 5 (this row's pin, tool and log, and row 778's RESULTS and log, committed inside the window). | **HOLDS** |

**7 of 7 HOLD.**

## Precisely what was compared to what
- PROVED at x86 and compared: the RETURN. p2's `unesc_x86j` (`vOfP (joinS …) size`: UA when |S| <= D, else NULL) on every case;
  p1's `unesc_p1_x86j_value` and B1's `unesc_b1_x86j_value` (`vT`, success) in their domains (p1: no argument hits the bug and
  |S| <= D; B1: |S| <= D).
- A SPEC comparison beyond the x86 conclusions: the user_args bytes against `spec` (tools/sudo_d6_native.py, row 552's spec read
  from the Lean definitions); every in-domain case agreed.

## What it says, and what it does not
- The square's bottom corners agree for sudo on 60,605 cases per build, both shipped versions and the agent fix, at two
  optimisation levels; 1.9.5p1's faults (the CVE) and B1's faults on under-sized callers fall on the same cases, at the same
  offsets, on x86-64 as on arm64 (OS4; OS5 by count).
- With rows 777 and 778: **19 of the 23 hardened x86 headline theorems** now have an oracle arm (crc32 2, c-ares 8, sudo 9);
  adler, strlcpy and sumcopy need a native census first (row 780).
- Not the equivalence edge (outputs on finite populations, no simulation); Rosetta is a translator, not an x86-64 processor.
