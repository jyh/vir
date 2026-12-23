# STATUS-vir row 557: T's rule for a READ-ONLY global table — predictions, pinned BEFORE any change to T

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`, after rows 556 and 560. **When this file is
committed:** tools/llvm2s1.py is unchanged since row 553 (a41be8e's behaviour), and no term for the ORIGINAL crc32_z exists. Row 553
found the original REJECTED in every layer mode at `getelementptr … [256 x i32], ptr @crc_table` (CT2). Rows 555/556 were proved
over V1, where the table is a parameter.

## The rule (the design under test)
- A global `@G = internal constant [N x iK] [iK v0, …]` that the function's body names is entered as a **trailing pointer
  parameter** `%G` (after the C parameters): one more region, whose cap is one more argument of the term (`ARG_G`). Every `ptr @G`
  in the body reads as `ptr %G`. T's existing array GEP `[N x iK], ptr %G, i64 0, i64 k` and loads then apply unchanged.
- **Read-only:** a store into G's region is REJECTED. So is a non-`constant` global, and a global whose name is also a parameter's
  or a local's.
- **Its initializer is emitted**, not assumed silently: the GENERATED header names G as ASSUMED INITIALISED (C3), and the file defines
  `<name>_<G>_init : List Int`, the cells as T's layer writes an iK cell (`toInt_u K`, so unsigned).
- A function that names no global is translated exactly as before.

## Predictions
| id | prediction |
|---|---|
| TG1 | **Red first:** a selftest arm for the original crc32_z is written before the rule and goes RED on the unchanged T (REJECTED at the global, as CT2 found). |
| TG2 | With the rule, the original crc32_z.O0.ll is **ACCEPTED in all 8 layer modes**. The 8 non-layer modes still REJECT at the i64 xor (unchanged). |
| TG3 | **The original's term equals V1's term byte for byte except the definition's name** (the same 10 blocks, state layout, argument order `(crc buf len crc_table)`). In Lean, `tl_crc32 = tl_crc32_v1` is `rfl`, so rows 555 and 556 carry over to the original with no new proof step beyond that equation and the initializer's. |
| TG4 | The emitted `tl_crc32_crc_table_init` equals zTab (generated from crc32.h): 256 cells, by a kernel decide. The IR's initializer is signed (`i32 -301047508`) and T writes it `toInt_u 32`, so the cells are crc32.h's unsigned entries. |
| TG5 | **Refusals, each its own selftest arm:** a store into the global (planted into the original) is REJECTED; `@G = internal global` (not constant) is REJECTED; a global whose name is also a parameter's is REJECTED. |
| TG6 | **Nothing else moves:** every existing selftest arm stays green, and the committed terms (TL_adler, TL_strlcpy_mc, the sudo terms, TL_crc32_v1, …) regenerate byte for byte. |
| TG7 | ≤ 80 lines changed in llvm2s1.py (rule + header + init), ≤ 6 new selftest arms, and ≤ 3 Lean builds for the carry-over (crc32_safe and crc32_value for the original, plus TG4's decide). |

**What would show this file wrong:** a term for the original that differs from V1's in any block; an existing term that changes;
a store into a constant global that T accepts; a row edited after T's change is committed.
