# PREDICTIONS — STATUS-vir row 598: the O111 square on sum_copy, written once by citation

Pinned 2026-12-02 by the 135th vir head on local branch `brownfield-layer`, BEFORE RESULTS-SUMCOPY-SQUARE.md exists, before
tools/sq_item5.py exists, and before any native or T run for this row. **No Lean is written or built for this row.** The
square is the one in the seat brief of 2026-11-28 on the square (its seven edges, its two node items, and the
fix packet's five items). SURVEY-S2B-FIFTH §4 chose sum_copy because the square closes on it: the plants are its refuted twins,
and the fix is sum_copy itself.

## The object (to be written after this pin)
- **RESULTS-SUMCOPY-SQUARE.md**, one file. Each edge and node of the square, for sum_copy and its two plants, gets ONE status:
  - **PROVED**: a kernel-checked theorem, named with its file, its build log and the commit that scored it;
  - **CHECKED**: an instrument that can fail (its reading and the mutant that showed it can fail), with no proof;
  - **TRUSTED**: nothing in this tree checks it;
  - **NOT ATTEMPTED**.
  Every PROVED cell is a citation of a RESULTS file already scored. Every limit rides in the line of the claim it limits.
- **tools/sq_item5.py**, the row's one new measurement (Python and clang only, no Lean): fix-packet item 5, "the patch changes
  nothing for inputs that never hit the bug", read for each plant on a grid. Grid: n in −3..20 and L in 0..20 (504 inputs per
  program), src exactly L cells with src[j] = j + 1, and buf 16 cells. It runs on two axes:
  - **native**: clang -O0 with AddressSanitizer, src a heap block of exactly L bytes, one process per input. An ASan READ is a
    load fault and a WRITE a store fault;
  - **T**: T's reference interpreter on T's default term of each frozen -O0 file, region 0 of length L.
  It compares each plant with sum_copy on the same input.
- **tools/sq_item5_model.py**, committed WITH this pin: the counts below, derived from the three C sources by a model of their
  loops (rc 0). The model runs neither T nor a binary.

## Predictions
| id | prediction |
|---|---|
| SQ1 | **The edges, one status each:** (E1) clang front end, C → .ll: TRUSTED. (E2) T, .ll → S1: CHECKED, not proved (run_diff 400/400 on sum_copy; plant_R1 88 and plant_R2 75 ASan faults each matched by kind, row 480; T trusted for its semantics). (E3) lift, S1 → L2: PROVED by `rfl` at every argument for the int and layer alloc terms (`lift_sum`, `tl_lift_sum_copy`); for the frame term it holds by definition (`eSf n := raiseT (tl_sum_copy_fcv n)`), and **no `lowerT (raiseT (tl_sum_copy_fcv …))` theorem exists** (0 hits). (E4) compile + S2 + S3, L2 → the x86-64 we proved: PROVED for the frame term (`sumcopy_x86`, bf-320, `#stmt_id` IDENTICAL to G). (E5) clang back end, .ll → the x86-64 that ships: TRUSTED (used only as run_diff's oracle). (E6) the equivalence of the two binaries: NOT ATTEMPTED. **(E7, an edge the brief did not draw) T's alloc term → its frame term:** PROVED for the value at BF5's contract (`alloc_frame_value`, bf-315); the run-level refinement, arm (S): NOT ATTEMPTED. |
| SQ2 | **The node at L2:** the fix is PROVED safe and its value named on FOUR terms: int (`green` bf-005, re-proved by the stepper as `green_st` bf-091), poison (`greenP` bf-022), layer (`greenL` bf-044) and frame (`greenF` bf-311). Each is partial correctness. Three of the four are carried to S1 (`green_s1`/`green_nostick`, `greenP_s1`/`greenP_nostick`, `greenL_s1`); the frame term goes to x86 by E4 instead. |
| SQ3 | **The bug found at L2: FIVE refutation theorems, none over the frame term.** R1: `r1_refuted` (int, bf-011), `r1_refutedP` (poison, bf-025), `r1_refutedL` (layer, bf-046). R2: `r2_refuted` and `r2_refutedL` (bf-048). R2 under poison has a witness (`r2_witnessP`) and no refutation theorem. The plants' frame terms are CHECKED only (T's interpreter, FC4: 2 runs). A census of `theorem .*refuted` over Brownfield/ finds exactly these five for the plants. |
| SQ4 | **Fix-packet item 5, by the model (tools/sq_item5_model.py), and both axes must reproduce it exactly:** sum_copy done 304, READ fault 200. plant_R1 done 263, READ 221, WRITE 20. plant_R2 done 284, READ 204, WRITE 16. Against sum_copy: **plant_R2: 0 inputs where both finish and differ** (284 equal), and 20 where the fix turns a fault into a value. **plant_R1: 200 inputs where both finish and DIFFER** (n in 0..15 with L ≥ n + 1: R1 adds src[n]), 63 equal (n < 0), and 41 where the fix turns a fault into a value. So item 5 HOLDS for R2 on the grid and is **FALSE for R1 as worded**: R1's off-by-one is also a value bug on inputs where it does not fault. Native and T agree on all 1,512 runs (same value, or a fault of the same kind). |
| SQ5 | **The fix packet's five items, per plant:** (1) the source diff, mechanical by `diff`: R1 line 6 `<=` → `<`, R2 line 4 `17` → `16` (two tokens); (2) the violated invariant in one sentence: agent-written in RESULTS, marked as such; (3) the witness: PROVED (`r1_witness` bf-003, `r2_witness` bf-009, by `decide`) and CHECKED natively (row 480); (4) the patched code safe: PROVED down to x86 (SQ1 E4, SQ2); (5) **no theorem exists** (0 hits for a statement relating a plant's run to sum_copy's), and SQ4 is a measurement, not a proof. **Limit, in the same line:** the fix was not FOUND by an agent; the plants were planted from sum_copy, so the square shows a fix CARRIED, not discovered. R2's refutation names the fault's line (6), not the defect's (4) (RESULTS-R2-DUAL Finding 1, Addendum 1 F1). |
| SQ6 | **Budget:** RESULTS-SUMCOPY-SQUARE.md ≤ 120 lines; tools/sq_item5.py ≤ 120 lines; **0 Lean builds**; 0 edits to existing files in this tree (`git diff --diff-filter=MDR` from this pin to the scoring commit lists none). |

**The red for SQ4's instrument (a check is validated by its ability to fail):** tools/sq_item5.py takes `--mutant-fix`, which
swaps sum_copy's source for a copy whose clamp is 15 (line 4). Predicted: under the mutant, plant_R2's "both finish and differ"
is no longer 0 on either axis, and the native and T axes still agree with each other.

**What would show this file wrong:** an edge or node whose measured status is not the pinned one; a sixth refutation theorem
for the plants, or one over a frame term; a theorem for item 5; any SQ4 count off by one on either axis; native and T disagreeing
on any run; a Lean build fired for this row; this file edited after RESULTS-SUMCOPY-SQUARE.md exists.
