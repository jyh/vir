# RESULTS — STATUS-vir row 750, crc32_z's stage 0: the HARDENED term, its SAFETY and its VALUE (pinned fec31d5)

Scored by the 179th vir head on local branch `brownfield-layer`. The order: the measurements bf-636 (red: the address form) and
bf-637 (green) and the pin with tools/mk_crc32_cvj.py (fec31d5); the objects, bf-638's log, ADDENDUM 1 and the red; bf-639.

**zlib's crc32_z, translated with a read of a non-byte buf cell faulting, is memory-safe and computes CRC-32 at L2.**
`CVSJ.crc32_cvj_safe` and `CVVJ.crc32_cvj_value` are the plain cv claims plus ONE premise, `hbyte`: every cell of buf's region
holds a byte (the table's region needs none: its 32-bit reads take no statement). The term's 9 statements are stepped by
`vrunCJ`/`vrunCVJ` (NEW S2B/StepJC) with no hand step. Before the pin, bf-636 showed that crc32's `*buf++` reads sit at
LEFT-NESTED offsets (`o + 1 + 1 …`), so each address carries both its nested and folded forms (30 facts); bf-637 then measured
the two block-4 trip lemmas just over the default (203–211k) and each carries a disclosed 400000.

| id | measured | verdict |
|---|---|---|
| HE1 | TL_crc32_cvj byte-equal to the scratch print (`cmp` 0): 9 statements, 27 loads, 0 stores, 0 `FAULT`. StepJC declares nothing (0 theorem/def lines; three `macro`s, each with its `syntax` and `macro_rules`: 9 items). | **HOLDS** |
| HE2 | bf-638: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming a new file; the four modules built. | **HOLDS** |
| HE3 | `crc32_cvj_safe` (63 → 101 tokens) = the plain with EXACTLY the `hbyte` binder added (scratch stmt_diff.py, the plain renamed by the generator's own rules); it, `v3`, `v4body` on [propext, Classical.choice, Quot.sound]; `ite_cases` 0 → 0, `letIteT` 0 → 0. | **HOLDS** |
| HE4 | `crc32_cvj_value` (98 → 136) = the plain plus exactly `hbyte`; it and `u4` on the three; `cvj_init_eq` built (by `rfl`). | **HOLDS** |
| HE5 | One `set_option maxHeartbeats 400000` in each proof file, on v4body and u4; bf-638 has no error. | **HOLDS** |
| HE6 | bf-639 (audit, v4body's `hb4n` and `hb4` deleted): `saltbuild EXIT=1`, **ONE error, at :110:26** (`Application type mismatch`, the jump's first `rfl`), as pinned; `v4body`, `v3`, `crc32_cvj_safe` read `sorryAx`, `eCvj'_eq` does not. | **HOLDS** |
| HE7 | 4 logs (bf-636 … bf-639) against the bound 5. `git diff --name-only --diff-filter=MDR fec31d5^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 8). | **HOLDS** |

**7 of 7 HOLD.**

## What it says, and what it does not
- **The both-forms rule met a new shape:** an offset T writes as a chain (`(o + 1) + 1`) is not the folded `o + 2` to omega's atom
  matcher. Which of the two forms the steppers' simp leaves was not isolated (both are given; the red deletes both).
- crc32's stages 1–3 (SrcCv: `iterate 68` for 52, cut 59 for 55, by DESIGN §3), stage 4a and the witness are not done. 4 logs so
  far against the row's 12–16.
