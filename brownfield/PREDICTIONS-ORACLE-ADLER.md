# PREDICTIONS — STATUS-vir row 780 (first program): adler32's native census and its x86-64 TEST ORACLE

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/adler_oracle_x86.py has built or run
anything. No Lean. PRICE-ORACLE-X86's arm O1 for `adler_x86j` (S2B/X86Avj.lean:47; its conclusion is AdlerSpec's `adlerVal`,
`bits 64`). Adler had no native census (only VA1's four inputs, controls/adler-value-1), so this tool makes one and runs it on
arm64 (the native control) and on x86-64 in one pass.

## Measured before the pin (not predictions; Python only, a scratch script loading the pinned tool)
- **The TIE:** the transcription of AdlerSpec.lean's definitions reproduces the file's own four `example` lines, PARSED from the
  file (VA1: the native C's outputs): `adlerVal 1 wikiCells 0 9 = 300286872` holds (300286872); the `≠ 4294901744` line holds
  (the transcription gives 917488: the C and the spec differ there, as AdlerSpec says, "Add. 1's red"); `= 17629453` and
  `= 16580862` hold.
- **The census:** 1,025 cases (lengths 0..40 × five patterns × five running checksums); **1,020 in `adler_x86j`'s domain** (its
  premise `hb0`: when len = 1, half1 < 65521), 5 off it (len 1 with b0 = 65535; the zeros one of them is VA1's case (ii)).
- The spec mutant (BASE 65521 → 65519) separates **678** of the 1,020 in-domain cases from `adlerVal`.

## The object
tools/adler_oracle_x86.py (committed with this pin): three builds of tools/diff/main_adler.c + object-ADLER/adler32_z.c: N arm64
-O0 (controls/adler-value-1/CMD.txt's recipe), A `-arch x86_64` ASan -O0 -g, B `-arch x86_64` ASan -O2 -g. ONE run, its output in
logs/oracle-adler-x86.out.

## Predictions
| id | prediction |
|---|---|
| OD0 | The tool's TIE line: "4 example line(s) parsed from AdlerSpec.lean; ALL HOLD". |
| OD1 | All three builds rc 0; `file`: arm64 for N, x86_64 for A and B. |
| OD2 | At N, A and B: **1020 of 1020** in-domain cases equal to the proved value (adlerVal); ASan reports 0; rc 0. |
| OD3 | Off the domain (reported, not compared): the same count at N, A and B, and **at most 4 of 5** equal adlerVal (VA1's case (ii) is one of the five, and there the C and the spec differ). |
| OD4 | The spec mutant differs from each build's run on **678 of 1020** in-domain cases (it follows from OD2). |
| OD5 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` lists 0; with `A`, the control). |

## What would show this file wrong
any OD line other than predicted (an in-domain mismatch at N is a defect in the transcription, the tie or the census; at A or B
alone, in clang's x86-64 path or Rosetta); this file edited after the run, except a dated addendum.
