# STATUS-vir row 735: the HARDENED c-ares count — a PRICE (no Lean)

Written 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, after row 734 (RESULTS-HARDENED-ZV-5: the hardened
size function, 17 logs). Nothing here is a prediction.

## Measured
- **Seven poison statements, not one.** `grep -o 'letOp .load'` over the stored terms: TL_cares_count_mcv.lean 7,
  TL_cares_size_fixed_mcv.lean 1. Under `--poison-join` each load gains one `letE (ite (0 ≤ v ≤ 255) (ret 0) (load [cap, −1];
  ret 0))` statement.
- **The plain count chain** (tools/s2b_stage_census.py, cares_cnt): 0a 1 · 0b 3 · 1 1 · 2 2 · 3 1 · 4 2 · extra 1 = 11 logs. Its
  value proof GreenCaresCountCvV.lean is 234 lines and its in-range proof SrcKv.lean 182 (the size function's: 135 and 111).
- **What row 734 needed per poison statement:** in the value proof, one `refine letIteT_rule rfl (by simp [S₂, Const.toBool,
  Const.ofL1, <the byte facts at that address>]) ?_`; in the in-range proof, `srcR_letE (srcR_iteB …) (fun … => ?_)`, a short
  `vrunRSN` for the else arm, and `pj_head_ret` + `cases` for the continuation. Both were inserted BY HAND at the one site.

## The route
1. **Teach the steppers the statement once (generic; recommended first).** One `vstepV` alternative that applies `letIteT_rule`
   and discharges the test from context facts (as its `ite_true_rule` alternative already does with `vomega`), and one
   `vstepRSN` alternative that applies `srcR_letE` and closes the two sub-goals by the same moves as row 734. Control: re-prove
   the size function's `z1` and `z1B` with the extended steppers and NO hand step (they must stay green and the hand steps
   become dead). 2–4 logs.
2. **The count by row 734's renames**, the byte premise threaded, its seven reads' facts in context where the value proof's
   loop reads them. 10–16 logs (the plain 11, plus the premise's threading and one red per stage group).
3. The writers (33 blocks each) only after the count: their reads are the name's bytes, the same premise.

## The risk
The value proof's byte facts are per ADDRESS: at each read the proof must have `0 ≤ fn (name + j) ≤ 255` for that j in context.
A stepper cannot invent the address; the facts come from `hbyte` instantiated by hand, or a stepper alternative that tries
`hbyte` on the address it finds (a `first` over `omega`-closed bounds). If neither works, step 2 is a hand insertion at seven
sites, and its band widens to 14–20.

## ADDENDUM 1 (2026-12-05, the 174th head, before row 735's stage-0 pin): FIVE poison statements, not seven
"Seven" above counted `letOp .load` in the plain term and assumed each gains a statement. Measured on T's `--poison-join` print
(a per-block census of the dispatcher, PREDICTIONS-HARDENED-KJ-0): blocks 1, 2, 3, 7 and 8 each have one data read and one
statement; the loads in blocks 4 and 6 are movechk's probes of the moved pointer (their value is unused) and gain none. So five
reads need byte facts, at offsets `p` (blocks 1, 2), `p + 1` (3), `0` (7) and `p + -1` (8). The route and the band are unchanged.
