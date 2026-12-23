# RESULTS — STATUS-vir row 777: the bottom edge as a TEST ORACLE, first arm, crc32 (pinned de8c8d7)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the pin with its tool (de8c8d7, before any run); the
tool's ONE run, logs/oracle-crc32-x86.out (664d2cc). No Lean.

**On all 1,025 cases, clang's x86-64 code for crc32 returns the value our x86 theorem proves our compiled code returns.** Two
`-arch x86_64` builds of the same C (the native harness's ASan -O0 flags, and -O2), run under Rosetta, each equal `crc32Val`
(CrcSpec.lean; the conclusion of `crc32_x86j`) on every case, with no ASan report; both mutant controls read exactly their pinned
figures, so the comparison can fail and did where it should.

| id | measured (logs/oracle-crc32-x86.out) | verdict |
|---|---|---|
| OC1 | Both builds rc 0, 0 warning lines; `file`: "Mach-O 64-bit executable x86_64" for each. | **HOLDS** |
| OC2 | A: "1025 cases, 1025 equal to the proved value (crc32Val), 0 not; ASan reports 0; rc 0". B: the same line. | **HOLDS** |
| OC3 | A and B: `crc32_z_V1(0, "123456789", 9) = 0xcbf43926`. | **HOLDS** |
| OC4 | A and B: the table mutant "differs from the proved value on 199 of 1025 cases"; rc 0. | **HOLDS** |
| OC5 | A and B: the spec mutant "differs on 916 of 1000 non-empty cases; agrees on 80 of 80 zero-register cases". | **HOLDS** |
| OC6 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; `git diff --name-only --diff-filter=MDR de8c8d7^..664d2cc` from the toplevel lists 0; with `A`, the 3 new files (the control). | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- The square's two bottom corners agree for crc32 on a 1,025-input corpus: clang's x86-64 back end (at two flag sets, as Rosetta
  executes it) and our proved x86 program return the same CRC, because ours is PROVED to return crc32Val (or take the resource
  exit) and clang's was MEASURED to return it. This is the brief's "clang's binary is first a test oracle on a corpus", for the
  first program.
- It is not the equivalence edge: no simulation, outputs only, 1,025 inputs. Rosetta translates x86-64 to arm64; an x86-64
  processor (PRICE-ORACLE-X86, arm O2) is not in this result. The resource-exit disjunct of our theorem is not excluded off the
  witness inputs.
- Next by the price: c-ares (8 headline theorems, 5,471 names) and sudo (9, 20,202 cases), each a tool loading its native
  harness by path; adler, strlcpy and sumcopy need a census first.
