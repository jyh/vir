# RESULTS-CARES-WHOLE-X86-X1 — STATUS-vir row 801, stage X1: the whole of c-ares `ares_create_query`'s VALUE at x86

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-X1 as pinned. Two logs of record, bf-832 (green)
and bf-833 (red), after one declared probe (bf-831). **All three predictions HOLD.**

## Verdict
- **`cares_whole_x86j_value`:** every terminating source run of c-ares 1.12.0's `ares_create_query`, as the typed instance S2B
  compiles, is matched at some x86 step count by an x86 state R3-related to a word run that ends `done` with words
  VRel-related to query's return code (`bits 32`), or by a resource exit.
- The hypotheses are `query_wj`'s (name's first zero at z < 2^31, the heap region of query's size), the five parameters in
  range, the loader's facts, and the code-size facts (`hbytes`, `hNm`, `hNt`).
- The code-size facts stay hypotheses: the code is 23.6× the largest count that closed, which is row 802's problem.
- This is the whole function's first x86 theorem. It took ONE application of G, on stage 3's `wj_srcInRange_typed`, and it
  built at the first try.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| G1 | bf-832 `Brownfield.S2B.X86Wj`: `saltbuild EXIT=0`, 0 errors (`:L:C:` 0, `^error` 0), 0 `sorry`, module 1.2 s; wj_noFaultPV and cares_whole_x86j_value each on `[propext, Classical.choice, Quot.sound]`; `STMT-ID S3.B.G.compile_x86_noovf ⊒ cares_whole_x86j_value: IDENTICAL (the allowance fired 1 time(s))` | **HOLDS** |
| G2 | bf-833 `attempts/X86WjRed.lean`, after bf-832: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0) at **48:58**, "Application type mismatch" (the swapped environment) | **HOLDS** |
| G3 | 3 logs: bf-831 probe, bf-832, bf-833. PLAN's X1 price was 3–5 | **HOLDS** |

## Limits
- This is the value only. X2, the OUTPUT at x86 (the heap's query bytes, *bufp and *buflenp read back through `G_mem`), is the
  next stage. Row 803/804's generators handle ONE output region and must be re-aimed at three.
- Two stage-3 declarations carry disclosed budgets (S3c-2b). Arm B is queued.

## ADDENDUM (192nd head, 2026-12-06): the two disclosed budgets are GONE
Row 801 ARM B (RESULTS-CARES-WHOLE-X86-S3C2B-ARMB, 5 of 5 HOLD; pin 93169ce; bf-841 green, bf-842 red as pinned) cut blocks 46
and 51 into pieces under the default budget. SrcWj4.lean has no `set_option`, and w51R, w46R and w46F are byte-identical to
a8f8ad0's. The sentences above that name the budgets, or ARM B as queued, describe the state before that stage.
