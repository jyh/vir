# RESULTS — STATUS-vir row 593, stage 0a: sum_copy's frame-cap term, probed (PREDICTIONS-SUMCOPY-FCV0)

Scored by the 133rd vir head on local branch `brownfield-layer`. The pin is fa5400f. Brownfield/SumCopyFcvProbe.lean was
committed with the pin, before its first build.

**bf-305: `saltbuild EXIT=0` at the FIRST build** (target Brownfield.SumCopyFcvProbe, `ticket P2`). It has 0 errors in both
orders and no `sorry`. TL_sum_copy_fcv built in 1.0 s, and the probe in 1.0 s.

| id | measured | verdict |
|---|---|---|
| FV1 | One build, EXIT=0, 0 errors, no `sorry`; TL_sum_copy_fcv elaborates. | **HOLDS** |
| FV2 | `wf_sf` (`Tm.wfB 2`), `fn_sf` and `ok2_sf` at n = 5 by `decide +kernel`, each on [propext]. | **HOLDS** |
| FV3 | `wf_sf_short` (`Tm.wfB 1 … = false`) and **`ok2_alloc` (`Tm.ok2` of T's alloc term = false)**, each on [propext]. | **HOLDS** |
| FV4 | Row 593's stage 0a edited no existing file after its pin. The range fa5400f..HEAD also carries the tool edits of row 594 (splice_entry.py, block_map.py, named in PREDICTIONS-SUMCOPY-CV) and row 589's RESULTS-ADLER-SRC addendum. | **HOLDS** for this stage's edits |

## Reading
- **The frame step is what makes sum_copy an S2 term.**
  - The frame term passes `Tm.ok2`, S2's acceptance test. T's alloc term fails it, as Fragment2.lean's S2-A says ("no `alloc`
    or `free` (regions come from the caller)").
  - The two terms come from one C function and one translator, and differ only by `--frame-cap`.
- ⊢₂ (TypingB) is stage 1's (PREDICTIONS-SUMCOPY-TYPED, bf-307 queued). The value and safety are stage 0b's
  (PREDICTIONS-SUMCOPY-CV, bf-306 queued).
