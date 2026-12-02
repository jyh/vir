# STATUS-vir row 569: S2's chain above Sim2 over TypingB — results against PREDICTIONS-S2B-CHAIN (1697ac8)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- the predictions 1697ac8;
- tools/mk_s2b_chain.py and its four outputs, committed before any build (b45f738);
- bf-206 GREEN at the first build.

**S2's source-level refinement re-runs, by renames alone, over the cap-admitting typing.** `compile_refines_noovf` (NoOvfSrcB),
the top of compiler/VIRC's chain below Driver, builds on `[propext, Classical.choice, Quot.sound]` with `(hty : HasTypeB Γ₀ Δ₀ e τ)`
in place of ⊢₂. It needed 0 proof edits, as did every file below it. With row 568, SURVEY-S2B-TYPING §4's part (i) is DONE as a
mechanical copy: 5 files, 2,147 generated lines, 0 edits.

## Scored
| id | measured | verdict |
|---|---|---|
| SC1 | Each output differs from its source in exactly **4 lines** once the renames and imports are undone: 2 header lines, a blank line and the axioms line (`diff`, all four). The import lines re-pointed: S2 (Sim2), NoOvf (S2), Compose (S2), and NoOvfSrc (NoOvf, Compose). The renames per file: S2 T2 2; NoOvf A2 9, L2 2, T2 2, iA 5; Compose T2 2; NoOvfSrc T2 2. These are the census's figures. The first run REFUSED on a false survivor: `inferA_soundB` contains `inferA_sound`. The survivor check was fixed to count old minus new; the rename itself was unchanged. The partial output was untracked and deleted. | **HOLDS** |
| SC2 | bf-206: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `VIRC.s2_converse`, `VIRC.compile_converse`, `VIRC.s2_refines_noovf` and `VIRC.compile_refines_noovf` (the B copies) each print `[propext, Classical.choice, Quot.sound]`. Sim2B was replayed. **0 proof edits.** The typing hypotheses, read from the outputs: `s2_refines_noovf`, `compile_converse` and `compile_refines_noovf` each take `(hty : HasTypeB Γ₀ Δ₀ e τ)`. `s2_converse`'s statement names no typing (it is stated over the IR and word states). | **HOLDS** |
| SC3 | **1 build**, against ≤ 3. | **HOLDS** |

## What remains of SURVEY §4
- **(ii)** a TypingB derivation for crc32's cap-var term (16 KB body): a decidable checker for TypingB, or annotations from T.
  TypingB has no cap-constant rule, so it is the OPEN term over Γ₀ = `[tcap, tcap]` that must be typed, with Δ₀ = `[true, true]`.
- **(iii)** Driver (the S1 + S2 composition, `[tcap]` 9 times) and S3's entry and driver (`[tcap]` 32 and 18 times), generalised to
  n caps and a `bits 64` result.

## Limits
- Every B file stays in namespace VIRC, so none can be imported beside its original. (iii) imports S3, which imports the originals,
  and that is where a namespace (and possibly the first edit) will be needed.
- `HasTypeB` is weaker than ⊢₂, so these theorems are about MORE terms than the originals. The proof is the original's text, but no
  claim is made here that the original arm's linear discipline is preserved: for crc32 it is not needed, because the term never
  allocates, stores or frees.
