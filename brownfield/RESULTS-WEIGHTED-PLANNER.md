# RESULTS — STATUS-vir row 612: the weighted stage-3 planner (PREDICTIONS-WEIGHTED-PLANNER, pinned c35ee38)

Scored by the 138th vir head on local branch `brownfield-layer`. No Lean was run. The order:
1. the pin and tools/weighted_planner.py, committed before the tool's first run (c35ee38). step_cost_table.py's join became a
   function in the same commit, its printed table byte-identical.
2. The counting run, `logs/weighted-planner.out` (rc 0; it reproduces: `python3 -I tools/weighted_planner.py`).
3. The reads below. Each is of a committed RESULTS file, and none moves a block between sets.

## The weights (derived by the tool from logs/bf-346.log; the run's first section)
- **Measured classes:**

  | class | W |
  |---|---|
  | ite p2 | 40,115.7 |
  | ite p3 | 79,109 |
  | load p0 | 1,809 |
  | load p2 | 21,434.3 |
  | load p3 | 41,076 |
  | store p0 | 2,163 |
  | store p2 | 22,522 |
  | letE p0 | 460 |
  | `.m` p0 | 697 |

- **Fixed costs:** entry 2,033; JUMP leaf 10,418; `ret` leaf 2,021.
- **Derived by the pinned rules:**
  - load at p1 and p4–p7 (p7: 685,898.7);
  - store at p1;
  - `.m` at p1;
  - split ites (p0 and bare `not`) at W(load, 0) = 1,809, assumed.

## Scored
| id | measured | verdict |
|---|---|---|
| WP1 | COST(m2 b9) 212,314 against efull 213,720 (−0.7%), over θ. COST(m2 b8) 142,757 against dfull 141,351 (+1.0%), under θ. | **HOLDS** |
| WP2 | Positives flagged **3/4**: crc32 b4 1,517,526; adler b18 235,894; adler b24 236,591. **strlcpy b3 156,378 is under θ.** | **FALSE** |
| WP3 | Negatives flagged 0 of **86**. The pin typed "85": it is 93 blocks − 4 positives − 1 reported − 2 fitted = 86. That was a typed count, not a derived one. | **HOLDS** |
| WP4 | The highest negative is D6 b12, at 142,757, equal to COST(m2 b8) (+0.0%). It is the same C statement, and the same tree up to slot names. | **HOLDS** |
| WP5 | sum_copy b4 (REPORTED, a kernel failure) costs 54,193, not flagged. | **HOLDS** |

## Two reads of the record (each changes no verdict)
**1. strlcpy b3 is a TRIP positive. Neither per-block planner can see it.**
- RESULTS-STRLCPY-SRC, "What happened": in bf-266/267 **"block 3 PASSES"**. The single error moved to the end of the succ trip.
  "The budget is spent CUMULATIVELY over one trip's blocks".
- The cure was a cut of the TRIP: s2R0, s3R (block 3 and its 4→7→8 arm) and s5R. It was not a cut inside block 3.
- The weighted model's 156,378 for block 3 alone agrees with that record.
- PREDICTIONS-CUT-PLANNER's positive list, taken from SURVEY-S2B-FIFTH Addendum 2 as corrected, called it a per-block positive.
  That mislabel is in the SET.
  - WP2 is scored FALSE as pinned.
  - Row 610's CP3 counted the same block as a flagged positive (free score 6 = θ). That flag fell on a block whose own walk fits.
- A future pin's positives should name the DECLARATION that crossed (a block, or a trip of blocks), never a block alone.

**2. The doubling rule overstates high prim counts.**
- crc32 b4's 1.5M comes from one load each at p = 4, 5, 6 and 7, together 1,286,060 of its walk. Every one of those weights is an
  extrapolation: bf-346 measured nothing above p = 3.
- The record proves that block in TWO declarations, s4 + s4b (RESULTS-S2B-SRC-A SA2), each under the 200,000 budget. So it is
  about 400,000 at most, against the model's 1.5M.
- The flag is right; the magnitude is not. crc32 was also proved with another stepper (vrunR, SrcR): a second limit, printed by the
  tool.

## Post hoc, NOT pinned and NOT scored
**The weighted cost ORDERS this population where the free count tied.**
- Every positive is above every negative: the lowest positive is strlcpy b3 at 156,378, the highest negative D6 b12 at 142,757.
- With strlcpy b3 read as a trip positive (read 1), the three per-block positives are all ≥ 235,894. The pinned θ = 200,000 then
  separates them from all 86 negatives.
- Both statements were fitted after reading this run. They are recorded so that no later head takes either as a rule that was
  found.

## WP1 can fail: three backward mutants (a symlinked scratch mirror; the tree is never written)
| mutant | what it changes | WP1 |
|---|---|---|
| control (unmutated) | nothing | HOLDS |
| W1 | every ite split (both arms summed) | FALSE (b8 −5.2%, b9 +1.9%) |
| W2 | a decided ite takes its cheaper arm | FALSE (b9 −30.3%, b8 −30.0%) |
| W3 | the JUMP leaf's close dropped | FALSE (b8 −6.4%) |

W1 is red by only 0.2 points past the 5% tolerance. The fitted arms' infeasible branches are short (a guard's `then` arm is two or
three cheap steps), so this control sees an all-split mistake only weakly. W2 and W3 are clear.

## Next (STATUS-vir row 613, P2, optional)
A DECLARATION planner:
- the cost of a list of blocks walked in one declaration, a trip being the sum along its path;
- pinned from these weights;
- validated on strlcpy's recorded declarations: the original one-declaration trip red, and s2R0, s3R and s5R green.

A Lean profile of loads at p ≥ 4 (crc32 b4's chain) would replace the doubling rule's extrapolation.
