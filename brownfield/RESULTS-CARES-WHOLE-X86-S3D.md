# RESULTS-CARES-WHOLE-X86-S3D — STATUS-vir row 801, stage S3d: STAGE 3 DONE for the whole of c-ares `ares_create_query`, from its top, on the typed instance

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-S3D as pinned. Two logs of record, bf-829 (green)
and bf-830 (red), after one declared probe (bf-828). **All three predictions HOLD.**

## Verdict
- **`cares_whole_srcInRange`:** c-ares 1.12.0's `ares_create_query`, T's hardened term closed by its four caps, evaluates
  in-range atoms at every configuration of its ⟶₂ run, on every store whose name region has length Ln ≤ 2^60. Nothing else is
  assumed: no cell value, no heap region, no room.
- **`wj_srcInRange_typed`:** the same holds of the typed instance S2B compiles. This is the premise the compiler's
  no-overflow theorem needs.
- **Stage 3's pieces, all built today:**
  - the skeleton (b4, b5, b53–b55);
  - S3b (b15–b45, ported from the writer);
  - S3c-1 (b0–b14, with the generic gep-chain join rule);
  - S3c-2a (b47–b50, b52);
  - S3c-2b (b46, b51, under two disclosed budgets);
  - S3d (the composition and the transfer).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| F1 | bf-829 `Brownfield.S2B.SrcWj5`: `saltbuild EXIT=0`, 0 errors (`:L:C:` 0, `^error` 0), 0 `sorry`, module 1.2 s; wj_block0, cares_whole_srcInRange, wj_srcInRange_typed each on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| F2 | bf-830 `attempts/SrcWj5Red.lean`, after bf-829: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0) at **19:143**, "Application type mismatch" | **HOLDS** |
| F3 | 3 logs: bf-828 probe, bf-829, bf-830 | **HOLDS** |

## Limits
- Stage 3 is the in-range premise. The whole's x86 theorem (G_mem with the read-back of `*bufp`, `*buflenp` and the heap) is
  the next stage, and it has no closed witness: row 799 measured the code at 23.6× the largest count that closed, which makes
  it row 802's problem.
- Two declarations (b46, b51) carry the disclosed budgets of S3c-2b. Arm B (cuts) is queued.

## ADDENDUM (192nd head, 2026-12-06): the two disclosed budgets are GONE
Row 801 ARM B (RESULTS-CARES-WHOLE-X86-S3C2B-ARMB, 5 of 5 HOLD; pin 93169ce; bf-841 green, bf-842 red as pinned) cut blocks 46
and 51 into pieces under the default budget. SrcWj4.lean has no `set_option`, and w51R, w46R and w46F are byte-identical to
a8f8ad0's. The sentences above that name the budgets, or ARM B as queued, describe the state before that stage.

**LATER (2026-12-06, the 193rd head; desk ADZ):** the "UNGROUNDED / no closed witness" reading above is SUPERSEDED. At one instance the whole's two x86 statements are CLOSED (RESULTS-CARES-WHOLE-X86-WIT4-RUN), their main side holds with no resource exit (RESULTS-CARES-WHOLE-X86-MAIN), and the harness reads both GROUNDED (RESULTS-HEADLINE-WHOLE-GROUND).
