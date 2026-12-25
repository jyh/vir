# STATUS-vir row 553: zlib `crc32_z` intake — results against PREDICTIONS-T-CRC32 (f53ec30)

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. The order of commits:
- predictions, with object-CRC32/ and extract.py's two files (f53ec30);
- the IR, T's 16 modes per file, and tools/crc32_interp_check.py before its run (15da473);
- logs/crc32-interp.out and logs/crc32-interp-control.out.

Every figure re-drives from object-CRC32/ by object-ADLER/CMD.txt's O0 command and `tools/t_modes.py`.

## Scores
| id | measured | verdict |
|---|---|---|
| CT1 | crc32_z.c and crc32_z_V1.c each compile at -O0: rc 0, 0 warnings (`*.cc.out`). | **HOLDS** |
| CT2 | **The 8 layer modes REJECT at the global,** as predicted: `outside the first subset: %arrayidx = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and2` (T-crc32_z.out). **The 8 non-layer modes reject EARLIER,** at `%not = xor i64 %1, -1` (the pre-conditioning `~crc`). The first subset has no i64 xor; the layer subset has. | **HOLDS in the layer modes; FALSE as written in the 8 non-layer modes** ("in every mode, at the first access to `@crc_table`") |
| CT3 | **T ACCEPTS crc32_z_V1.O0.ll in all 8 layer modes** (with and without poison, nodefault and movechk) **with no new rule.** The 8 non-layer modes reject at the same xor (T-crc32_z_V1.out: 8 accepted, 8 rejected of 16). | **HOLDS** |
| CT4 | T's interpreter on V1's term (layer, no-default, movechk) against a bitwise CRC-32 reference whose polynomial is crc_table[128] = 0xedb88320, read from crc32.h: **252 runs, 252 equal** (lengths 0-20 × 3 patterns × 4 initial crcs, 2^32 + 5 among them). **The control is RED:** with table[1] XOR 1 in the region, 56 of 252 differ (crc32-interp-control.out). On a second axis, the reference's crc32(0, "123456789") is 0xcbf43926, the CRC catalogue's published check value for CRC-32. | **HOLDS** |
| CT5 | A price, read and not measured: one T row for a read-only global table (about 30-60 lines with arms) makes the original's term exist. V1 needs none. | (a price, not scored) |

**Row 553 whole: CT1, CT3 and CT4 HOLD; CT2 HOLDS in every layer mode and is FALSE as written in the non-layer modes. CT5 is a
price.** The campaign runs layer mode, so the reading that matters holds: the only construct crc32_z needs beyond T at a41be8e is
the global table.

## What follows (STATUS rows 555-557, pre-approved by this intake, predictions first each)
- **555, V1 SAFETY at L2:** buf read within len, the table read within 256 by the `& 0xff` mask, and the unrolled loop. The stepper
  and adler's moving-slot route are reused, as adler_safe was.
- **556, V1 VALUE:** crc32_z_V1 computes the bitwise CRC-32 of buf, given that the table region holds zlib's table. A table lemma
  (each entry = 8 rounds of the bitwise CRC) is decided per entry by the kernel. Refutation by TLRefute's route on a wrong table.
- **557, the T row for a global constant table:** red first; it makes the ORIGINAL's term (C1 only) exist, and the proof should
  carry over with the table as a global region.

## What this does NOT claim
- Anything about the braided path (W defined), zlib's default 64-bit configuration. C1 removes it; that is zlib's configuration
  without W, not its default build.
- That T is correct: the interpreter check is T's own reference interpreter, not the native binary.
