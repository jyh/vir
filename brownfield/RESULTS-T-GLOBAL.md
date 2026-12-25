# STATUS-vir row 557: T's rule for a READ-ONLY global table — results against PREDICTIONS-T-GLOBAL (a78bee7)

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`. The order:
- the predictions a78bee7;
- T's rule, the selftest arm A20 and the term TL_crc32.lean in one commit, 94ac6b2, with A20 shown RED on the committed T and the
  full selftest GREEN on the new one before it;
- GreenCrc32Orig.lean, then bf-191 GREEN (fe108de).

**zlib's ORIGINAL crc32_z (the global `crc_table`, the configuration without W) is memory-safe and computes CRC-32 at L2 over T's
term:** `Brownfield.CRO.crc32_safe` and `CRO.crc32_value` are GREEN at the first build (bf-191, `saltbuild EXIT=0`, 0 errors in
both orders, no `sorry`), on `[propext, Classical.choice, Quot.sound]`. T now enters a constant global as a trailing READ-ONLY
region, and the original's term is V1's by `rfl`.

## Scored
| id | result | verdict |
|---|---|---|
| TG1 | A20, run on the COMMITTED T (HEAD's llvm2s1.py with A20 inserted, from a scratch mirror; logs/t-global-tg1-red.out), is **RED with 11 failures**: the 8 layer modes are REJECTED at `getelementptr … [256 x i32], ptr @crc_table`, and the 3 refusal plants are refused "for another reason" (that same rejection). No other arm fails. **Disclosed order:** the rule's code was typed BEFORE the arm was written, so the red was shown on the committed T rather than before the edit. Neither was committed before the red ran. | **HOLDS, order disclosed** |
| TG2 | With the rule, the original is ACCEPTED in all 8 layer modes, movechk off and on (A20). The 8 non-layer modes still REJECT at the i64 xor. | **HOLDS** |
| TG3 | In every accepted mode, A20 finds the original's Lean term equal to V1's after the dispatcher's name. The committed files TL_crc32.lean and TL_crc32_v1.lean differ only in their header comments (the null compare's source line, and the READ-ONLY GLOBAL note) and the added `tl_crc32_crc_table_init`. In Lean, `tl_crc32_eq : tl_crc32 = tl_crc32_v1 := rfl` (bf-191). crc32_safe and crc32_value are each `rw [eCrc_eq]` plus row 555's or 556's theorem. | **HOLDS** |
| TG4 | `init_get : ∀ j : Fin 256, tl_crc32_crc_table_init.getD j 0 = zTab.getD j 0` is one `decide +kernel`, on `[propext]`, and the length is 256. A20 also checks the emitted initializer against crc32.h's table read unsigned. | **HOLDS** |
| TG5 | Three plants, each REFUSED for its own reason (A20): a store into the global ("a store into the read-only global @crc_table"), `internal global` ("not constant") and a parameter renamed crc_table ("clashes"). | **HOLDS** |
| TG6 | The full selftest is GREEN (0 arms failed). `diff_t_versions.py <HEAD's T> <new T> --wide` gives 41 files × 16 modes = 656 runs, 0 differ. Each of the 13 sudo files and crc32_z_V1, as a plant, gives 0 differ. The control (crc32_z.O0.ll as a plant) DIFFERS in its 8 layer modes, old rejecting and new accepting, so the comparison can fail. TL_crc32_v1.lean and TL_crc32.lean regenerate byte-EQUAL. A program naming no global reaches lean_file with the same info, so its output is unchanged by construction. | **HOLDS** |
| TG7 | llvm2s1.py +65/−1, with A20 (one arm, three refusal plants) about 30 of those lines, so the rule, header and initializer are about 35, ≤ 80. ONE Lean build (bf-191), ≤ 3. | **HOLDS** |

## Limits
- **C3 is an assumption, named:** the theorem takes "the global's region holds T's emitted initializer" as a hypothesis (`hinit`),
  as T's header says. That the loader places @crc_table's initializer there is outside L2.
- **The global's cap is an argument:** in the term, the global is a region whose cap the caller supplies. No other code can reach
  it at L2, because T refuses any store into it and no pointer to it escapes the function. A program that passed `@G` elsewhere
  would also need G's region in each callee's precondition. That is not this program.
- Every other limit is row 556's: T is untrusted (its link to the C is row 553's interpreter check plus row 560's native check of
  the spec), the non-movechk term (row 558), and buf non-null.
