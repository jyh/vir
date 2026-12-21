# STATUS-vir row 528, piece R2: the router's WITNESS machine — results against PREDICTIONS-ROUTER-R2 (ea830a5)

*[2026-12-21: the branch `router-concrete`, which holds the Lean file and the logs of this page, is not published. The shas of it that this page cites
are not in the sha map.]*

Written 2026-12-01 by the 122nd vir head. The objects are on the main tree's LOCAL `router-concrete`. Every build ran on box-2
at a sha pushed there over ssh and matched by `rev-parse` first. The order:
- the probe (de7562d). k7-042 was a NON-VERDICT: the push was refused because the branch was checked out there, so the audit
  ran at 362b4c2 and read `file_sha256=MISSING`. k7-043 at the matched sha was GREEN;
- the predictions (brownfield ea830a5);
- R2 and its red, committed together before either build (da6f22d), the red's line declared in the commit;
- the red k7-044, then the library k7-045;
- the logs at 2685606 and 1a24d50. Transport sha256 is EQUAL for each log.

## The result
`K7.driverCall_r` is **GREEN at the library's first build** (k7-045, `saltbuild EXIT=0`, 0 errors in both orders, on
`[propext, Classical.choice, Quot.sound]`):

`driverCall_r {σ : Store} {p : Int} (b : W) (hR : σ.R = Finmap.singleton p 87) (hpl : Placed σ) (hwin : p + 87 ≤ 0x2000000) :
 S3.DriverCall (layR σ) (capWords scaleLay p 87) (scaleMem σ) (cpuR σ p b)`

**The router's calling contract is satisfiable on the concrete layout, for every store whose one 87-cell region sits below ENV.**
The witness `cpuR` holds the 87 cells and the driver's five words, and no field depends on the region's contents. So the router
theorem's `hD` is not vacuous at R3's instantiation.

## Scores
| id | measured | verdict |
|---|---|---|
| RW1 | The statement above: hR, hpl and hwin, plus the code base b, which is a parameter and not a hypothesis. There is NO RegionAt, σ.WF or CellsInR. | **HOLDS** |
| RW2 | No new lemma: the probe's `cellsMem`, `cell_apart`, `cells_read` and `memR` moved in. Their text is unchanged except `readN_writeN`/`readN_writeN_apart`, which are written `VIRBridge.`-qualified in `cells_read` (the library file opens VIRBridge only for driverCall_r). Beyond them come `cpuR` and `driverCall_r`. probe_ret's and probe_cell's proofs are inlined as the `ret` and `rep` fields. ret, cb16 and cb24 close by 4, 3 and 2 `readN_writeN_apart` frames and `readN_writeN`. words takes 1 frame at j = 0 and none at j = 1. **Only `rep` reads through a cell write**, by `cells_read`. Nothing unrolls 87 writes. | **HOLDS** |
| RW3 | stopped, r14, rbx, r12 and rsp are `rfl`. hi and stk are `decide` after σ leaves the goal. **But hi's simp set is `[layR, capWords, List.length_cons, List.length_nil]`, not the predicted `[layR, capWords]`:** p stays inside capWords' list until its length is computed. I added the two before the first build, by reading. | **HOLDS on the method; FALSE as worded on hi's simp set** |
| RW4 | **k7-044** (the red, RouterR2Mut, ret0 written at rsp0 + 8): `saltbuild EXIT=1`, its FIRST error at the pinned :186, ret's closing `readN_writeN`. **But it shows THREE errors, not one.** :186 is a `whnf` heartbeat timeout, not a clean mismatch: `exact` sends the unifier through readN/writeN at the two concrete addresses. The same timeout is then reported at the enclosing `ret := by` (:182) and at the declaration (:173, "synthesize pending MVars"). All three are in driverCall_r, and every other declaration in the file keeps its axiom line. | **FALSE as written on the count (3, not 1)**; the step is as pinned |
| RW5 | Axioms are the three for all six declarations (layR_vals, live_lt, layR_ok, hlive_r, cells_read, driverCall_r). R2 is **98 lines ≤ 120**. **2 builds after the probe** (the red, then the library green at its first build) against at most 3, each `ticket P1` at a rev-parse-matched sha. | **HOLDS** |

**R2 whole:** 3 of 5 HOLD. RW3 holds on its method and is FALSE as worded on one simp set. RW4 is FALSE on its error count.
The probe settled the price's one risk before any prediction, and the library was green at its first build.

## What the red teaches (for R3's red and later reds)
A red that ends at `exact <lemma> _ _ _` against concrete memory addresses can fail by a heartbeat TIMEOUT instead of a type
mismatch. A timeout is re-reported at every enclosing elaboration. To get ONE error, use a red whose failing step is a
`rw` (no pattern match), or check the address explicitly (`show` with the mutated address), so the unifier is never asked to
compute memory. Card: a seat card's family.

## SLIPS (mine)
- k7-042 ran against a stale tree: I pushed to a branch checked out in box-2's clone and did not read the push's rc before the
  build. Since then the clone stays DETACHED, every build is preceded by `rev-parse` equal to the pushed sha, and each harvested
  log is moved aside on box-2, because its committed copy otherwise blocks the next checkout (it did, twice).

## What this does NOT claim
- That the router RUNS from cpuR: that is R3 (the closed size facts, `hcanon`, and `router_x86_run` at cpuR with rip := the base).
- Anything for a store with more than one region, or one placed above the window.

**What would show this file wrong:** a figure that does not re-drive from the logs at router-concrete 2685606 and 1a24d50, or a
statement that differs from the source at da6f22d.
