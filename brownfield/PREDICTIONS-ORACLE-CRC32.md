# PREDICTIONS — STATUS-vir row 777: the bottom edge as a TEST ORACLE, first arm (crc32)

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/crc32_oracle_x86.py has run. No Lean.
PRICE-ORACLE-X86 (row 775) recommended arm O1: clang's x86-64 code for the same C, run under Rosetta, compared against the value
our x86 theorem PROVES our compiled code returns. For crc32 that theorem is `crc32_x86j` (S2B/X86Cvj.lean:44), whose conclusion is
`crc32Val`, the function tools/crc32_native.py transcribes from CrcSpec.lean (the polynomial read, never typed).

## Measured before the pin (not predictions)
- The box (row 775, logs/oracle-x86-probe.out): Rosetta present; `clang -arch x86_64` builds run; x86-64 ASan detects a planted
  overflow under Rosetta.
- The same cases on arm64 (logs/crc32-native.out, row 560): "1025 cases, 1025 equal to the spec"; check value "0xcbf43926";
  the spec mutant "differs on 916 of 1000 non-empty cases; agrees on 80 of 80 zero-register cases"; the table mutant "differs from
  the spec on 199 of 1025 cases".
- The harness's table mutant writes a WRITABLE copy of the table (controls/crc32-native/main_crc.c), so it is well-defined at any
  optimisation level.

## The object
tools/crc32_oracle_x86.py (committed with this pin): crc32_native.py loaded by path, its cases, spec and runner reused verbatim;
two `-arch x86_64` builds of the same two C files: A at the harness's flags (ASan, -O0, -g), B at -O2 without ASan. ONE run, its
output in logs/oracle-crc32-x86.out.

## Predictions
| id | prediction |
|---|---|
| OC1 | Both builds rc 0; `file` reports x86_64 for each (and not arm64). |
| OC2 | Build A: **1025 of 1025 cases equal to the proved value**, ASan reports 0, rc 0. Build B: **1025 of 1025**, rc 0. |
| OC3 | The check value at both builds: `0xcbf43926`. |
| OC4 | The table mutant at both builds differs from the proved value on **exactly 199 of 1025** cases (the arm64 figure: the mutant is well-defined C, so any correct compilation of it computes the same outputs); rc 0. |
| OC5 | The spec mutant scored against each build's real run: differs on **916 of 1000** non-empty cases, agrees on **80 of 80** zero-register cases (the arm64 figures; they follow from OC2). |
| OC6 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` from the toplevel lists 0; with `A`, the control). |

## What a disagreement would mean (a finding, never routed around)
A case where clang's x86-64 code differs from crc32Val, with the arm64 build agreeing, is a defect in clang's x86-64 path, in
Rosetta, or in the C's portability (an LP64 or ABI assumption), and it is diagnosed before any other program's arm runs. The
oracle compares outputs on 1,025 inputs; it is not the equivalence edge, and Rosetta is not an x86-64 processor.

## What would show this file wrong
any OC line other than predicted; this file edited after the run, except a dated addendum.
