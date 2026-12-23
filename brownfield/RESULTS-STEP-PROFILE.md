# RESULTS — STATUS-vir row 611: a step profile of stage-3 cost (PREDICTIONS-STEP-PROFILE, pinned be7bf03)

Scored by the 138th vir head on local branch `brownfield-layer`. The order:
1. the pin, the generator, the scorer and the generated attempts/StepProfileM2.lean (be7bf03, before the build);
2. the scorer driven on two synthetic logs first: one built to hold everywhere, one to fail everywhere, each scored as built;
3. **bf-346** (one P2 audit): `saltbuild EXIT=0`, 0 errors in both orders, 26 readings for 26 `#count_heartbeats in` sites;
4. `logs/step-profile-bf346.out` (tools/step_profile_score.py, rc 0);
5. post hoc, `logs/step-cost-table-bf346.out` (NEW tools/step_cost_table.py, rc 0). It joins each increment to the T step it
   walks and scores nothing.

The readings are elaboration only (`debug.skipKernelTC`), in hb_table's units, beside `maxHeartbeats` 200000.

## The two series
| k | y9R `t ≠ 0` arm: step | Δe_k | y8R arm: step | Δd_k |
|---|---|---|---|---|
| 0 | (entry: goRR, `unfold mvRet`, vnorm) e0 = 1,762 | | (entry: goR 8, vnorm) d0 = 2,304 | |
| 1 | ite `t+1 = 0` (2 prims, decided) | 41,375 | ite `o+1 = 0` (2, decided) | 35,495 |
| 2 | letE | 445 | letE | 707 |
| 3 | load, probe at `t+1−1` (2) | 22,090 | load, probe at `o+1−1` (2) | 19,077 |
| 4 | letE | 442 | letE | 609 |
| 5 | store at t (0) | 2,163 | load at o (0) | 1,809 |
| 6 | ite `(t+1)−1 = 0` (**3**, decided by ht0) | **79,109** | `.m` ofInt | 789 |
| 7 | letE | 395 | ite `t+1 = 0` (2, decided) | 43,477 |
| 8 | load, probe at `(t+1)−1−1` (**3**) | **41,076** | letE | 475 |
| 9 | letE | 320 | load, probe at `t+1−1` (2) | 23,136 |
| 10 | store at `(t+1)−1` (**2**) | **22,522** | `.m` toIntU | 605 |
| 11 | | | letE | 287 |
| 12 | | | store at t (0) | 2,163 |
| walk | e10 − e0 | **209,937** | d12 − d0 | **128,629** |
| full | efull | 213,720 | dfull | 141,351 |

## Scored
| id | measured | verdict |
|---|---|---|
| SP1 | e9 = 189,177 < 200000 ≤ e10 = 211,699; efull 213,720; every d_k and dfull ≤ 141,351. The instrument reproduces bf-330's crossing at the same step. | **HOLDS** |
| SP2 | mean Δe6..10 = 28,684.4 against mean Δe1..5 = 13,303.0: ratio 2.16 (≥ 2 predicted). | **HOLDS** (by its number; its stated reason is not what the increments show, below) |
| SP3 | d12 − d0 = 128,629 against (e10 − e0)/2 = 104,968.5. y8R's walk is 61% of y9R's, not under half. | **FALSE** |
| SP4 | e0 = 1,762 (< 100000 predicted). The entry is not the cause; d0 is 2,304. | **HOLDS** |
| SP5 | The largest Δe is at k = 6 (79,109), the inner guard, whose condition holds `add[add[x.3, (1,)], (-1,)]`. | **HOLDS** |

**SP2's reason is wrong while its number holds.** The pin said the later steps cost more "as F1 suggests", meaning growth along
the arm. The increments show no positional growth in y9R:
- its late letE steps (395, 320) cost less than its early ones (445, 442);
- the late-to-early ratio comes from the three late steps whose operand nests `add[add[t, 1], −1]`.

y8R's matched steps grow about 20%, with plain operands: the guard 35,495 → 43,477, the probe load 19,077 → 23,136.

## The finding
**Stage-3 cost tracks each step's KIND and the PRIM COUNT of its operand, not the number of steps and not whether the step is
free.** By kind and prim count, over both series (step_cost_table.py's last section):

| kind | prims | n | Δ |
|---|---|---|---|
| ite (decided from context) | 2 | 3 | 35,495 · 41,375 · 43,477 |
| ite | 3 | 1 | 79,109 |
| load | 0 | 1 | 1,809 |
| load | 2 | 3 | 19,077 · 22,090 · 23,136 |
| load | 3 | 1 | 41,076 |
| store | 0 | 2 | 2,163 · 2,163 |
| store | 2 | 1 | 22,522 |
| letE | 0 | 8 | 287 – 707 |
| `.m` | 0 | 2 | 605 · 789 |

Read off that table:
- **Three kinds carry the cost.** An ite decided from context costs about twice a load at the same prim count. A store or load whose
  offset has no prim costs about 2,000. letE and `.m` cost under 1,000.
- **One more prim nesting about doubles a step.** The ite goes 41k → 79k and the load 22k → 41k; a store goes 2k → 22.5k once its
  offset carries prims.
- **The stepper's own rule order is consistent with this** (SrcRN `vstepRSN`):
  - an operand with no prim closes by `inRL_of_noPrim rfl`, and any prim sends it to the `hinr` fallback;
  - a guard is decided by trying `srcR_ite_true`'s `simp <;> vomega` first (it fails on a false guard), then `srcR_ite_false`.
  - This is a reading of the rule order, NOT a measurement of where inside a step the heartbeats go.
- **Why y9R crosses and y8R does not:** y9R's arm has the nested offset on three steps (6, 8 and 10). Those three cost 142,707 of
  its 209,937. y8R's arm has two 2-prim guards and two 2-prim probes, and no nesting.
  - The free-step rule counted both arms at 6 (RESULTS-CUT-PLANNER CP3). Weighted by kind and prims, they differ by about 80,000.

**What this does not establish:**
- It is two arms of one program: nine (kind, prims) classes, with n = 1 for four of them. A weight table fitted here is a model to PIN and then
  test on other blocks, not a result.
- The kernel's share is excluded by design (sum_copy b4's failure was kernel-side).
- A SPLIT ite (a data test on a bound variable) walks both arms in one declaration. Neither series has one, so the cost of a split
  is unmeasured here.

## Next (STATUS-vir row 612)
A WEIGHTED planner, pinned from this table alone before it reads any other block:
- weights per (kind, prims), with a stated rule for prim counts not seen here;
- decided guards scored by their costlier arm, split ites by both arms;
- θ = the budget 200000.

It is scored on RESULTS-CUT-PLANNER's validation sets (m2 b8 and b9, the two arms fitted here, are excluded). It can fail: a
negative over the budget, or a positive under it.
