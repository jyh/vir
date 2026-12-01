# STATUS-vir row 560: the crc32 VALUE spec against the NATIVE C — results against PREDICTIONS-CRC32-NATIVE (a2d4d6d)

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`. The order: predictions a2d4d6d → the harness 71c6a4a
(tools/crc32_native.py, controls/crc32-native/main_crc.c) → the cap shown to bind → one run (logs/crc32-native.out) → the
mutant's agreement list (tools/crc32_native_mutagree.py, logs/crc32-native-mutagree.out).

**Row 556's spec `crc32Val` (CrcSpec.lean) equals zlib's crc32_z_V1 compiled natively on 1,025 of 1,025 cases**, with 0 ASan
reports. The polynomial was read from CrcSpec.lean's `def poly` (0xedb88320) and the table from crc32.h.upstream; nothing expected
was typed.

## Scored
| id | result | verdict |
|---|---|---|
| CN1 | One clang -O0 `-fsanitize=address -Wall` link of main_crc.c and crc32_z_V1.c (unedited): rc 0, 0 warning lines. | **HOLDS** |
| CN2 | 1,025 cases (lengths 0-40 × zeros, 0xff, ramp, digits, LCG × crc 0, 1, 2^32 − 1, 2^32 + 5, 2^64 − 1): **1,025 equal, 0 not; 0 ASan reports**; native rc 0; buf allocated at exactly len bytes. | **HOLDS** |
| CN3 | The native run on (crc 0, the digits, len 9) printed **0xcbf43926**, the catalogue value. | **HOLDS** |
| CN4 | (i) The spec with poly ^ 1 differs from the native result on **916 of the 1,000 non-empty cases** (≥ 700) and AGREES on **80 of the 80** zero-register cases, as pinned. (ii) The native run with crc_table[1] ^ 1 differs from the spec on **199 of 1,025** (0 ASan reports). Both controls are RED. **But the pinned population is WRONG as written:** it says "of the 820 cases with len ≥ 1", and there are 1,000 (40 lengths × 25). I typed 820 instead of deriving it (1,025 − 205, as if every length-0 cell were 205 cases; there are 25). The bound and the 80 hold against the real population. | **HOLDS on its bound and its 80; its population figure FALSE as written** |
| CN5 | `CAP_MB=300 … --cap` exited 9 at 336 MB, before the real run. The real run peaked at 37 MB under 2048. | **HOLDS** |

## Beyond the predictions
**Of the 84 non-empty cases where the polynomial mutant agrees with the native result**, 80 are CN4's zero-register cases. The other
4 are crc 0 over 1-4 bytes of 0xff (logs/crc32-native-mutagree.out). c0 = 0xffffffff, and each 0xff byte clears the register's low
8 bits, so crc8 is a plain shift and the polynomial is never applied. After 4 bytes the register is 0. This is the same mechanism
as the 80, in a population the prediction did not derive. The mutant's reach is therefore 916 of 1,000. A check of the polynomial
needs a case where it is applied, which every LCG and ramp case gives.

## Limits
- The spec is CrcSpec's definitions transcribed into Python, read by hand against the Lean (crcBit, crc8, byteB, crcRun,
  crc32Val); only the polynomial is read from the file's bytes. The Lean's own catalogue check (CV2) and this run agree on
  0xcbf43926.
- This ties the spec to the C. Row 556 ties T's term to the spec. The C-to-term link is still T's translation, checked by row
  553's interpreter run (252/252), not by proof.
- V1 only (the table a parameter), and a 64-bit macOS uLong, the same assumption the spec makes.
