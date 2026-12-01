# STATUS-vir row 560: the crc32 VALUE spec against the NATIVE C — predictions, pinned BEFORE the harness

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`, after row 556 (RESULTS-CRC32-VALUE f1e1823).
**When this file is committed:** no harness, case file or binary exists for this row, and nothing has run. Row 556's claim is about
T's term; T is untrusted, so the spec `crc32Val` (CrcSpec.lean) is tied to the C only through T. This row checks the spec against
the C itself, as row 552 did for D6.

## The method
- **The C:** object-CRC32/crc32_z_V1.c as committed (the extract, unedited), its own translation unit, compiled by clang at -O0
  with `-fsanitize=address -Wall`. A harness TU includes crc32.h.upstream itself for the table (with the three names it needs
  defined), allocates buf at EXACTLY len bytes, and calls `crc32_z_V1(crc, buf, len, crc_table)`.
- **The spec:** crc32Val computed in Python from CrcSpec.lean's definitions, transcribed (crcBit, crc8, byteB as the cell's low 8
  bits, crcRun, crc32Val at 64 bits, crc read as `BitVec.ofInt 64`). Nothing expected is typed.
- **The cases:** lengths 0-40 (across the 8-block boundary and the tail), 5 byte patterns (zeros, 0xff, a ramp (37i + 11) mod 256,
  the digits '1'+(i mod 9), a seeded LCG), 5 initial crcs (0, 1, 2^32 − 1, 2^32 + 5, 2^64 − 1): 1,025 cases.
- An RSS cap of 2048 MB, shown to bind first.

## Predictions
| id | prediction |
|---|---|
| CN1 | Both TUs compile with rc 0 and 0 warnings under -Wall. |
| CN2 | **1,025 of 1,025** native results equal the spec's, with 0 ASan reports. |
| CN3 | The case (crc 0, the digits, len 9) gives 0xcbf43926 natively: the catalogue value, read off the native run. |
| CN4 | **Controls, each RED:** (i) the spec with the polynomial's low bit flipped differs from the native result on at least 700 of the 820 cases with len ≥ 1, and AGREES on the 80 zeros-pattern cases whose pre-conditioned register c0 is 0 (crc 2^32 − 1 and 2^64 − 1): there the register stays 0 and the polynomial is never applied; (ii) the native run with crc_table[1] ^ 1 (a writable copy of the table, a harness flag) differs from the spec on at least one case. |
| CN5 | The cap binds: a deliberate over-allocation under it exits 9 before the real run. |

**What would show this file wrong:** a mismatch in CN2; a control that does not red; a row edited after the harness is committed.
