# RESULTS — STATUS-vir row 598: the O111 square on sum_copy (PREDICTIONS-SUMCOPY-SQUARE, 09abaa7)

Scored by the 135th vir head on local branch `brownfield-layer`. The order:
1. the pin (09abaa7), with tools/sq_item5_model.py and its counts;
2. tools/sq_item5.py and its four readings (9023380), the row's one new measurement;
3. this file, by citation. **No Lean was written or built for this row** (the last build in logs/ is bf-321, row 596's).

Every theorem cited below was read in its own build log: its `depends on axioms` line and `saltbuild EXIT=0`, 25 of 25
(control: greenF's line in bf-005.log reads 0). Every axiom list is within [propext, Classical.choice, Quot.sound]. The one
exception is `tl_lift_sum_copy`, an `rfl` with no axioms line printed: its module built in bf-028 (EXIT=0, 0 errors).

## 1. The square, for sum_copy (the seat brief of 2026-11-28 on the square)
| edge or node | the brief's kind | status | what stands behind it, and its limit |
|---|---|---|---|
| E1 clang front end, C → .ll | [M] | **TRUSTED** | object/CMD.txt's recipe; object/SHA256SUMS fixes the bytes (frozen 11-28), not their meaning. |
| E2 T, .ll → S1 | [M] | **CHECKED** | run_diff: sum_copy 400/400; plant_R1 88 and plant_R2 75 ASan faults, each matched by a T fault of the same access kind, and a mutant killed by kind matching (RESULTS-SPIKE, row 480). T is trusted for its semantics (12-04 page §3 item 1). |
| E3 lift, S1 → L2 | [A] (here by `rfl`) | **PROVED** | `lift_sum` (bf-002, the int term), `tl_lift_sum_copy` (TLLift, the layer term), `lift_tyF` (S2B/TypedSf.lean:31, bf-307, the typed frame term the x86 chain uses), each `rfl` for every argument. |
| node: safety at L2 | [A] | **PROVED** | `green` (bf-005), `green_st` (bf-091), `greenP` (bf-022: no uninitialised read), `greenL` (bf-044), `greenF` (bf-311). Partial correctness; BF5's contract is the agent's, unchecked against any caller. |
| E4 compile + S2 + S3, L2 → the x86-64 we proved | [M+] | **PROVED** | `sumcopy_x86` (bf-320), `#stmt_id` IDENTICAL to G (RESULTS-SUMCOPY-X86). The buffer is a caller region, not carved from rsp; heap allocation is not covered. |
| E7 T's alloc term → its frame term (not drawn in the brief) | [M] | **PROVED for the value** | `alloc_frame_value` (bf-315): from one store under BF5's contract, neither faults and both return `b32 (sumTo f p (min n 16))` (RESULTS-ALLOC-LINK). Run-level refinement, arm (S): NOT ATTEMPTED. |
| E5 clang back end, .ll → the x86-64 that ships | [M] | **TRUSTED** | used only as an oracle (run_diff's and sq_item5's native side, -O0). |
| E6 equivalence of the two binaries | [A] | **NOT ATTEMPTED** | no clang object, assembly or disassembly is in the tree (`git ls-files`: 0). |

**Read as a whole:** the right-hand path (T → lift → L2 → x86) is PROVED from S1 down, for the frame term, with the value tied
back to T's default term by E7. Both untrusted arrows of the brief (E1, E5) and T's semantics (E2) stay in the trust base,
because E6 was not attempted. The brief's sentence "neither untrusted arrow is in that function's trust base" does not yet
hold for sum_copy.

## 2. The bug side: the two plants (object/plant_R1.c, object/plant_R2.c)
| plant | defect | kernel witness (by `decide`) | refuted at L2 | native |
|---|---|---|---|---|
| R1 | line 6, `i <= n` | `r1_witness` (bf-003): the S1 run sticks at the LOAD of src[16] | `r1_refuted` (int, bf-011), `r1_refutedP` (poison, bf-024), `r1_refutedL` (layer, bf-046); `greenL_false_R1` (bf-046) | 88 ASan READ faults, each matched |
| R2 | line 4, clamp 17 | `r2_witness` (bf-009): sticks at the STORE to buf[16] | `r2_refuted`, `r2_refutedL`, `green_false_R2`, `greenL_false_R2` (bf-048); under poison a witness only (`r2_witnessP`, bf-024) | 75 ASan faults, each matched (READs at src[16]: run_diff's src is 16 cells, so buf's bound is not reached there) |
- No plant has a theorem over its FRAME term. T's interpreter shows both frame terms stop at a store index fault (FC4, 2 runs).
- A refutation names the FAULT, not the defect: R2's fault is line 6, its defect line 4 (RESULTS-R2-DUAL Finding 1, Add. 1 F1).

## 3. The fix packet (the brief's five items), per plant
1. **The source diff** (mechanical, `diff object/sum_copy.c object/plant_R*.c`): R1 line 6 `i <= n` → `i < n`; R2 line 4
   `if (n > 17) n = 17;` → `if (n > 16) n = 16;`.
2. **The violated invariant, one sentence each** (agent-written, HERE, by this head):
   - R1: *the loop runs i = 0 … n inclusive, so it reads src[n], one past the n cells the caller supplies, and at n = 16 it also
     writes buf[16], one past buf.*
   - R2: *the clamp admits n = 17, so the loop reads src[16] and writes buf[16], one past buf's 16 cells.*
3. **The witness:** PROVED (`r1_witness`, `r2_witness`), and CHECKED natively (row 480).
4. **The patched code is safe:** PROVED down to the x86 we proved (§1: the L2 node, E3, E4).
5. **"The patch changes nothing for inputs that never hit the bug": NO theorem** (no statement in Brownfield/ names both a
   plant term and a sum_copy term). MEASURED instead (tools/sq_item5.py with F1, logs/sq598-item5-f1.log; n −3…20 × L 0…20):

| against sum_copy | both finish, equal | both finish, DIFFER | the fix turns a fault into a value | both fault |
|---|---|---|---|---|
| plant_R2 | 284 | **0** | 20 (n ≥ 17, L ≥ 16) | 200 |
| plant_R1 | 63 (n < 0) | **200** (n 0…15, L ≥ n + 1) | 41 | 200 |

   **Item 5 holds for R2 on the grid, and is FALSE for R1 as worded:** R1's off-by-one is also a VALUE bug. Wherever it does
   not fault it returns one cell more than sum_copy (src[n] added). So R1's packet must state the value change, not deny it;
   the brief's item 5 presumes a bug whose only effect is the fault.
- **Limit, in the packet's own line:** the fix was not FOUND by an agent. The plants were planted from sum_copy, so the square
  shows a fix CARRIED to the binary's semantics, not discovered. The grid is 504 inputs per program, not a proof.

## Scored
| id | measured | verdict |
|---|---|---|
| SQ1 | E1 TRUSTED, E2 CHECKED, E4 PROVED, E5 TRUSTED, E6 NOT ATTEMPTED, E7 value PROVED / arm (S) NOT ATTEMPTED, as pinned. **E3 for the frame term is PROVED, not "by definition":** `lift_tyF : lowerT (eTyF n) = tl_sum_copy_fcv n := rfl` (bf-307, [propext]). The pin's needle `lowerT (raiseT (tl_sum_copy_fcv` reads 0 only because eTyF is the RETYPED lift; I had read TLLift.lean and the probe, not stage 1's file. | **PART FALSE** (E3's frame clause) |
| SQ2 | The fix PROVED on four L2 terms (int, poison, layer, frame), as cited in §1; three carried to S1 (`green_s1` bf-007, `green_nostick` bf-010, `greenP_s1`/`greenP_nostick` bf-022, `greenL_s1` bf-044), the frame term to x86 by E4. | **HOLDS** |
| SQ3 | The five `¬ Triple` refutations are exactly the five pinned (by name over Brownfield/, and by reading every theorem in Refute, RefuteP, R2Refute, TLRefute and Witness). None is over a frame term; R2 under poison has a witness only. **But the plants' refutations number EIGHT:** `green_false_R2`, `greenL_false_R2` and `greenL_false_R1` refute green's and greenL's own statements with a plant in place. The pin's needle (`refuted`) could not see them. | **PART FALSE** (the count: 8, not 5) |
| SQ4 | **First run (logs/sq598-item5-nof1.log reproduces it line for line): native 3 of 1,512 off the model, all at L = 0; T 0 off.** Cause, probed directly: this box's ASan returns from malloc(0) a block whose first byte READS (malloc(0)[0] = 190 = 0xbe, ASan's fill; the control malloc(1)[1] is a heap-buffer-overflow). F1 poisons that byte. **With F1: native = model = T on all 1,512 runs, every pinned count exact** (sq598-item5-f1.log, rc 0). | **PART FALSE at the first run; HOLDS after F1**, named here |
| SQ4 red | `--mutant-fix` (clamp 15): plant_R2 both-finish-and-differ = 5 on BOTH axes; native vs T 0 of 1,512 (sq598-item5-mutant.log). | **HOLDS** |
| SQ5 | Items 1–4 as pinned; item 5: no theorem (census above), SQ4 a measurement; the carried-not-discovered limit and R2's fault-vs-defect line ride in §3's lines. | **HOLDS** |
| SQ6 | This file ≤ 120 lines; tools/sq_item5.py 103 lines; **0 Lean builds**; `git diff --name-status --diff-filter=MDR 09abaa7` to this commit lists nothing. | **HOLDS** |

## Findings beside the verdicts
1. *(WITHDRAWN as a T defect by Addendum 1: T's alloc is L2's `nextBase`, and a zero-length region is not an L2 store.)*
   **T's reference interpreter aliases at a zero-length region** (tools/llvm2s1.py `interp`, its `alloc` case): a new region's
   base is the highest region END, which equals a zero-length region's own base, so buf lands on src. Without the sentinel,
   T is 52 of 1,512 off (sq598-item5-nosent.log). 52 = 20 + 16 + 16 is exactly what the aliasing predicts at L = 0 (derived
   after the run). run_diff never meets it (its src region is always 16 cells). Not fixed here, since SQ6 forbids an edit in
   this row. It is recorded for T's next row.
2. **Two of my own needles were narrower than my claims** (SQ1's lift needle named `raiseT`; SQ3's needle named `refuted`).
   Each was caught by a second axis (a census of the whole tree; a reading of every theorem in the plant files), not by the
   needle itself.

## Limits
- §1's statuses are for sum_copy alone, and its plants are planted, not found in the wild.
- Partial correctness throughout: "every terminating run". The resource exit is S3's escape.
- §3 item 5 is a grid measurement on two axes, not a theorem.
- A non-author read is OWED.

## Addendum 1 (2026-12-02, the 135th head, same day): Finding 1 is WITHDRAWN as a T defect
- **What was wrong:** Finding 1 called the L = 0 aliasing a defect of T's interpreter. It is not. T's `interp` places an alloc at
  `max(ends + [0])`, which is L2's own `Store.nextBase` (l2/VIRL2/Store.lean:36, `(ends σ).fold max 0`), the same rule.
- **The input was ill-formed:** L2's `Store.WF` requires every region's length to be POSITIVE (`pos`, Store.lean:28). A src
  "region of 0 cells" (`R = {0: 0}`) is not an L2 store, so the T axis at L = 0 ran on a store L2 rules out. The sentinel kept
  that axis comparable with the native one; it did not mask a T bug.
- **What stays true:** the counts (52 of 1,512 off without the sentinel) and their derivation. A C caller's 0-byte src is, in L2's
  terms, a cap with no live region, and an alloc may then land on its base: that is L2's known base reuse (RESULTS-SPIKE, the
  temporal-safety limit), not a new finding.
- **Copies corrected in the same act:** STATUS-vir rows 598 and 604 (604 withdrawn), the 135th head's bank draft, a card of its
  memory, and a correction post on the bus beside the record that carried it.
