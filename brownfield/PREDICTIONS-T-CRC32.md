# STATUS-vir row 553: zlib `crc32_z` intake (paper's O111 survey §7 candidate 4, "for the x86 edge") — predictions, pinned BEFORE any IR file

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. **When this file is committed:**
- object-CRC32/ holds zlib's crc32.c, crc32.h, zutil.h and zconf.h at madler/zlib a28e8d5 (the commit of adler's object). Each
  was fetched by `gh api` (raw), and its blob matches the forge's sha: d8e452c77967, 3170de900b78, cb4f1acbcb32, 352ec3b834ff.
- object-CRC32/ also holds `extract.py`'s two outputs:
  - crc32_z.c is crc32_z alone, with C1 = zlib's own configuration without W (no braided path, no DYNAMIC_CRC_TABLE) and the
    global table from crc32.h :5-57;
  - crc32_z_V1.c is the same with C2 = the table passed as a PARAMETER, a declared change like sudo's D5/D6.
  Every other line is byte for byte the original's.
- No IR file exists; neither T nor its interpreter has run on either.
- T is at a41be8e (tools/llvm2s1.py, unchanged since).

## Predictions
| id | prediction |
|---|---|
| CT1 | Both files compile by object-ADLER/CMD.txt's O0 command (clang 21): rc 0, 0 warnings. |
| CT2 | **T REJECTS crc32_z.O0.ll in every mode,** at the first access to the global `@crc_table`. T has no rule for a global: its regions are parameters and allocas. Nothing before that refusal is new to T. The message is not predicted. |
| CT3 | **T ACCEPTS crc32_z_V1.O0.ll** in `--layer --no-default`, with and without `--movechk`, **with NO new rule.** Every construct is already covered: buf is a moving pointer slot (C1, row 531), the null compare (C2), gep `nuw` (C3), crc_table a non-moving region of i32 cells, xor/lshr/and on i64, and zext from i8 and i32 to i64. t_modes.py prints the 8 modes; the non-layer modes are not predicted. |
| CT4 | **T's interpreter on V1's layer term agrees with a reference CRC-32 computed bit by bit** (the reflected polynomial read from the table itself: crc_table[128] = 0xedb88320, derived from crc32.h's bytes, never typed). The check covers generated buffers: lengths 0-20 (so the unrolled loop runs 0, 1 and 2 times), every length with three byte patterns, and initial crc ∈ {0, 1, 0xffffffff, 2^32 + 5}. Every result is equal. **The control is RED:** with one table entry changed (index 1), > 0 results differ. |
| CT5 | **The price, read and not measured:** one T row (a read-only global table as a region T can address, about 30-60 lines with arms) makes the original's term exist. V1 needs none. A value proof would then carry the table's 256 entries as the precondition's region contents, plus a table lemma (each entry = 8 rounds of the bitwise CRC), decided per entry by the kernel. |

**What would show this file wrong:** a T outcome on either file other than CT2/CT3's; a mismatch in CT4; a control that stays green; a
row edited after the first IR file is committed.
