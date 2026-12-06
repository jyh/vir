# RESULTS-CARES-WHOLE-X86-X2 — STATUS-vir row 801, stage X2: the whole of c-ares `ares_create_query` at x86 WITH ITS OUTPUT

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-X2 as pinned. Two logs of record, bf-837 (green)
and bf-838 (red), after three declared probes (bf-834 to bf-836). **All three predictions HOLD.**

## Verdict
- **`cares_whole_x86j_out`:** every terminating source run of c-ares 1.12.0's `ares_create_query`, as the typed instance S2B
  compiles, is matched at some x86 step count by one of two things:
  - a done run returning query's code, where the CPU's memory holds the OUTPUT the C specifies:
    - the heap's query bytes at every cell i < Lc (`put call (heapW …) gC`);
    - query's buffer pointer at *bufp;
    - its length at *buflenp;
  - or a resource exit.
- The hypotheses are X1's: `query_wj`'s, the five parameter ranges, the loader's facts, and the code-size facts.
- **Row 801's chain is complete from C to x86 for the whole function:**
  - T (the term from the program's top);
  - S12 (typed, statics, environment, a Transfer carrying value and store);
  - stage 3 (every block in range, from the top, on the typed instance);
  - X1 (the value at x86);
  - X2 (the output at x86).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| H1 | bf-837 `Brownfield.S2B.X86OutWj`: `saltbuild EXIT=0`, 0 errors (`:L:C:` 0, `^error` 0), 0 `sorry`; `cares_whole_x86j_out` on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| H2 | bf-838 `attempts/X86OutWjRed.lean`, after bf-837: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0) at **66:57**, "Application type mismatch" at the heap's `readback_cell` | **HOLDS** |
| H3 | 5 logs: bf-834, bf-835 and bf-836 probes, bf-837, bf-838. PLAN priced X2 at 2–4 | **HOLDS** (one over PLAN's price) |

## What stays open (each queued in STATUS-vir)
- **The code-size facts** (`hbytes`, `hNm`, `hNt`) are hypotheses. The code is 23.6× the largest count that closed (row
  799), so there is no closed witness. Row 802 prices a method.
- **Two disclosed stage-3 budgets** (S3c-2b, b46 and b51). Arm B (cuts) removes them without changing a statement.
- Partial correctness only, as for every program in this tree.

## ADDENDUM (192nd head, 2026-12-06): the two disclosed budgets are GONE
Row 801 ARM B (RESULTS-CARES-WHOLE-X86-S3C2B-ARMB, 5 of 5 HOLD; pin 93169ce; bf-841 green, bf-842 red as pinned) cut blocks 46
and 51 into pieces under the default budget. SrcWj4.lean has no `set_option`, and w51R, w46R and w46F are byte-identical to
a8f8ad0's. The sentences above that name the budgets, or ARM B as queued, describe the state before that stage.

**LATER (2026-12-06, the 193rd head; desk ADZ):** the "UNGROUNDED / no closed witness" reading above is SUPERSEDED. At one instance the whole's two x86 statements are CLOSED (RESULTS-CARES-WHOLE-X86-WIT4-RUN), their main side holds with no resource exit (RESULTS-CARES-WHOLE-X86-MAIN), and the harness reads both GROUNDED (RESULTS-HEADLINE-WHOLE-GROUND).
