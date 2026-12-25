# RESULTS — row 778: the bottom edge as a TEST ORACLE, the c-ares arm (pinned f4c00dd)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the population-derived counts (a scratch script, no
build) and the pin with its tool (f4c00dd, before any run); the tool's ONE run, logs/oracle-cares-x86.out (b6ff905). No Lean.

**For c-ares 1.11.0 (p1), 1.12.0 (p2) and the agent fix A1, clang's x86-64 code computes, on all 5,471 names, the rooms our
x86 theorems prove our code computes, and its writer returns the proved `retC (enc s)` in every theorem's domain.** Six
`-arch x86_64` builds (each version with ASan at -O0 and at -O2), under Rosetta. The control shows the room comparison can fail:
A1's rooms scored against 1.11.0's proved count differ on exactly the 1,369 names the two counts separate.

| id | measured (logs/oracle-cares-x86.out) | verdict |
|---|---|---|
| OA1 | All six builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable x86_64" for each. | **HOLDS** |
| OA2 | "room = the proved value on 5471 of 5471 names" for p1, p2 and A1, at A and at B. | **HOLDS** |
| OA3 | The writer returns the proved `retC (enc s)` on "5280 of 5280" in-domain names for p1, "5471 of 5471" for p2 and A1, at A and B. | **HOLDS** |
| OA4 | p1 off the domain: "a WRITE one byte past the room on 191 of 191", at A and B (191 ASan reports per p1 run, 0 for p2 and A1). | **HOLDS** |
| OA5 | p1 and p2 against the arm64-scored model: "0 disagreement(s) of 5471", at A and B. | **HOLDS** |
| OA6 | A1's x86 rooms scored against p1's `cntS` "differ on 1369 (the population predicts 1369)", at A and B. | **HOLDS** |
| OA7 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR f4c00dd^..b6ff905` lists 0; with `A`, 5 (this row's pin, tool and log, and row 779's pin and tool, committed inside the window). | **HOLDS** |

**7 of 7 HOLD.**

## Precisely what was compared to what
- PROVED at x86 and compared: each version's room (the size function's return: `cntK`, z + 2, `cntA1`) on every name, and the
  writer's RETURN (`retC (enc s)`: the encoded length, or -1) in each theorem's domain (p1 off the bug; p2 and A1 every name).
- A SPEC comparison beyond the x86 conclusions: the writer's first `ret` bytes against the Lean `enc`'s bytes (transcribed in
  tools/cares_enc_check.py); every in-domain name agreed. `retC` carries the length only.
- The proved values are Python transcriptions of the Lean definitions, each tied to its Lean text before this row: `cntS` (row
  709, "0 disagreements" with the harness's count on this population), `enc` (row 709 step 4), `cntA1` (transcribed in the tool
  from GreenCaresRelA1.lean's one line).

## What it says, and what it does not
- The square's bottom corners agree for c-ares on the corpus, both versions and the agent fix, at two optimisation levels, and
  1.11.0's off-domain behaviour (the CVE: one byte past the room on the 191 names that end in an escaped dot and that the writer accepts) is the same on
  x86-64 as on arm64, offset for offset.
- Not the equivalence edge; Rosetta is a translator; the resource-exit disjunct of our theorems is not excluded off the witness
  inputs. With row 777, 10 of the 23 hardened x86 theorems now have an oracle arm (crc32's 2, c-ares's 8); sudo's 9 are row 779.
