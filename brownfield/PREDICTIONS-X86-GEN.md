# PREDICTIONS — STATUS-vir row 583, step 1 (SURVEY-STMT-ID Addendum 1's remedy): the generic no-ovf composition G

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/X86Gen.lean exists.

## The object
**`Brownfield/S2B/X86Gen.lean`**, in `namespace S3.B.G` (nested, so names resolve as in Brownfield/S3T/Proved.lean's
`namespace S3.B` with `open VIRC VIRL1 VIRL2 X86`):
- **`compile_x86_noovf`**: compile_x86_proved's binders, verbatim, with `hsrc : SrcInRange (instL 0 vs e, σ)` added. Its conclusion
  is compile_x86_proved's FIRST conjunct with C3's changes (a) and (b) made: `∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧
  VRel … τ (valOf w) ws`, or the resource exit. Its proof is the composition the three program theorems each re-prove:
  `VIRC.B.s2_init`, `VIRC.B.compile_refines_noovf`, `lift3u` and `word_no_fault`.
- **`unesc_x86_of_gen`** (namespace `Brownfield.S2BX`): unesc_x86's statement, character for character, proved from
  compile_x86_noovf at D6's instance plus ONE rewrite, `uv_value_typed`'s `valOf w = valOf (vOfP …)`, which is C3's change (c).
  It is the elaboration check that unesc_x86 is G's instance with (c) alone. Defeq, not syntax, decides it; the MetaM tool (row
  583, next) is the syntactic check.

## Predictions
| id | prediction |
|---|---|
| XG1 | `compile_x86_noovf` is GREEN on the three axioms. It uses no lemma that compile_x86_proved, X86Uv and InstUv do not already use, and 0 existing files are edited. |
| XG2 | `unesc_x86_of_gen` is GREEN on the three axioms. Its proof is `intro`, ONE application of compile_x86_noovf, ONE `rw` by uv_value_typed's first conjunct, and an `exact`. No other step is needed, which shows that (a) and (b) are G's and (c) is the only program-specific change. |
| XG3 | **Budget:** X86Gen ≤ 90 lines; ≤ 2 builds at P2 on committed sources. |

## What would show this wrong
- G needing a hypothesis compile_x86_proved does not have, beyond `hsrc`;
- `unesc_x86_of_gen` needing a step beyond the one rewrite (a second program-specific change would exist);
- an axiom beyond the three;
- this file edited after X86Gen exists.
