# RESULTS — STATUS-vir row 583, step 1: the generic no-ovf composition G (PREDICTIONS-X86-GEN, pinned 71b3fc7)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. SURVEY-STMT-ID Addendum 1 (f91efa2): the finding that C3's changes (a) and (b) are structural;
2. the pin (71b3fc7);
3. X86Gen.lean, committed before its build (3b32ee6);
4. bf-281.

**GREEN at the first build** (bf-281: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; X86Gen 4.4 s).
- `S3.B.G.compile_x86_noovf` (G) and `Brownfield.S2BX.unesc_x86_of_gen` are on `[propext, Classical.choice, Quot.sound]`.

## Scored
| id | measured | verdict |
|---|---|---|
| XG1 | G is green on the three axioms. Its binders are compile_x86_proved's (Proved.lean:49), verbatim, plus `hsrc`. Its conclusion is compile_x86_proved's first conjunct with (a) `∃ W'` eliminated into `(.done ws, m')` and (b) the `.ovf` disjunct gone. The proof uses s2_init, compile_refines_noovf, lift3u and word_no_fault: the lemmas compile_x86_proved and X86Uv use, and no other. 0 existing files edited. | **HOLDS** |
| XG2 | `unesc_x86_of_gen` is green on the three axioms. Its statement text is IDENTICAL to unesc_x86's (2,139 characters, compared by script before the build). Its proof is `intro`, ONE application of G, ONE `rw` by uv_value_typed's first conjunct (change (c)), and `exact ⟨mm, h⟩`. **The pin did not foresee one thing**: the application's arguments include five premise-discharge terms (loader_ok's two projections, the NoFaultP from uv_noFaultP with k ≠ 0 and args_of_seg, and Lf ≤ 2⁶⁰ from Placed). These are G's hypotheses met from D6's premises, not a change to the statement. | **HOLDS** (with that note) |
| XG3 | X86Gen is **92** lines against ≤ 90. **1 build** (≤ 2), `ticket P2`, on committed sources. | **PART FALSE** (lines) |

## Reading
- **C3's changes (a) and (b) are now a THEOREM, not a reading.** Any program's x86 theorem that is G's instance needs only its value
  rewrite (c). unesc_x86_of_gen shows this for D6 by elaboration: after one rewrite, G's instance is unesc_x86's statement up to
  definitional unfolding.
- **What remains of row 583:** the syntactic check (the MetaM tool, SURVEY-STMT-ID's design, R1–R3) against G instead of
  compile_x86_proved. Its allowance for D6 is the single pair (the local `w`, `Brownfield.SD.vOfP`). crc32_x86 and strlcpy_x86 can be
  re-derived from G the same way (one rewrite each) before the tool scores them.
