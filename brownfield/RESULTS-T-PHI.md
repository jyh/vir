# STATUS-vir row 516: T lifts clang -O0's short-circuit `phi` (C `&&`, `||`) — scored (PREDICTIONS-T-PHI PH1–PH6)

Scored 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. The predictions (3a9348b) were committed before T changed
and before the probes ran through T. The writer is also the builder. **A non-author read is OWED.**

## The order of acts (git)
1. 3a9348b: PREDICTIONS-T-PHI.
2. probes/int/land.c and lor.c, compiled by object/CMD.txt's O0 line. PH1 was run against T as committed (514a503's T, plus row
   517's `--no-default` flag, which is off).
3. d2371f8: T's change, the probes and their .O0.ll, and probe_layer's SCALAR list. PH2–PH4 and PH6 were measured at this commit.
4. 958cbaf: TL_land.lean and TL_lor.lean (generated with `--layer`) and Brownfield/TLLiftPhi.lean. bf-054.

## The change
An `i1` phi at a block's head becomes a STATE slot, last in the dispatcher's layout. Each incoming edge's `jump` writes it from that
predecessor's operand (a constant, or a register of the predecessor block). The phi line itself binds its name to the slot's
projection, with no code. A phi-free function gets no slot, so its term is unchanged. Any other phi (a type other than `i1`) is
still REJECTED. A phi with no incoming value from a predecessor that jumps to its block is REJECTED by name. That is in the code,
and no probe exercises it.

## Scores
| id | measured | verdict |
|---|---|---|
| PH1 | At T before the change, all four runs (land and lor, int and layer) printed `REJECTED …: outside the first subset: %2 = phi i1 [ false, %entry ], [ %cmp1, %land.rhs ]` (lor: `true`, `%lor.rhs`), rc 3. | **HOLDS** |
| PH2 | After it, all four are `ACCEPTED`. probe_layer: land 6 of 6 AGREE and lor 6 of 6 AGREE with native (ASan + UBSan), and `TL2 disagreements: 0 of 69 runs over 13 accepted probes` (the 57 earlier runs plus these 12). | **HOLDS** |
| PH3 | `regen_cmp: 16 EQUAL, 0 DIFFER, of 16`. The population grew by one since the prediction's "15": row 517's TL_u32_add_nd.lean, which regenerates with its flag. `llvm2s1 selftest: 0 arms failed`, A14 included. Two mutants (scratch copies of T, one line each): swapped incomings fail 4 arms (all A14, by REJECTION, because the entry edge then reads `%cmp1`); every-edge-writes-`true` fails 12 arms (all A14, by WRONG ANSWERS). No other arm fails in either. | **HOLDS** |
| PH4 | `run_diff --layer`: sum_copy 400/400 (plain), plant_R1 400/400 (faults 88) and plant_R2 400/400 (faults 75), with `--asan`. | **HOLDS** |
| PH5 | bf-054 `saltbuild EXIT=0`, the row's one build. It built TL_land, TL_lor and TLLiftPhi (1.1 s each). `tl_s1_land` and `tl_s1_lor` read `[propext]`, with 0 errors and 0 sorry. | **HOLDS** (1 ≤ 2) |
| PH6 | `git diff --numstat` on llvm2s1.py reads 42 added and 6 deleted, 48 in all. The A14 arm is 14 added lines, so 34 changed lines outside it. | **HOLDS** (34 ≤ 40) |

## Findings
1. **The first mutant died for a reason other than the answer.** Swapping the incomings makes the entry edge read `%cmp1`, which
   is not defined there, so T REJECTS rather than computes. That shows A14 can fail, but not that its ANSWER check can. The second
   mutant (every edge writes `true`) runs and answers wrong. It is the one that reaches the axis, and 12 of its arms fail on the
   false cases.
2. **The flag-free design held.** No phi, no slot, so the 16 committed terms are byte-identical. That matters, because every
   proof on them (greenL, the refutations, row 515's census) stands untouched.

## What this does NOT claim
- A phi of any type but `i1`, or a phi whose incoming value is not a constant or a register of its predecessor.
- -O1 code, which has many phis. T reads -O0 only (object/CMD.txt).
- That T is correct. The probes agree with native on their inputs, and nothing more is claimed.

## Addendum 1 (2026-12-01, the 113th vir head): evidence's non-author read
evidence read 3a9348b → aa564ce from git-archive copies (record seat brief of read 516 at
455bb48cbc, with its scripts and outputs; bus @118,090,179). Its verdict is **CONCUR**: PH1–PH6 HOLD.
- What it reproduced: PH1 4/4; PH2 0 of 69; PH3 (including OWNER-TRUE's 12 failures); PH5; PH6 = 34.
- Its own probes, nested `&&`/`||` with 1–2 phis, read 0 of 162 wrong in both modes.

Its findings are taken here.
- **The pass-through is UNOBSERVABLE, and a mutant is declared EQUIVALENT.** evidence's PASS-CONST mutant (non-owner edges write
  `true` instead of passing the slot through) survives: the selftest reads 0 failed, and its probes read 0 of 162 wrong. OWNER-TRUE
  reads 112 of 162 wrong on the same probes, so the suite is not blind. The passed value has no reader, for three reasons:
  - each edge builds its tuple from its own predecessor's env;
  - a phi name is bound only in its owner block;
  - a use outside the owner is REJECTED (its plant: "use of %2 with no value in this block").
  So **PASS-CONST is EQUIVALENT**, with those three facts as the argument.
- **F1 (LOW), taken.** PH3's predicted "15" was stale WHEN WRITTEN. TL_u32_add_nd.lean was committed at fa49b3f, before the prediction
  3a9348b. So the row's "the population grew by one since the prediction" does not hold: the population was already 16. evidence's
  header-derived census reads 16/16 at d2371f8 and 18/18 at aa564ce. regen_cmp lives only in a session scratch dir, so a committed
  header-derived regen tool would let a prediction cite a count rather than type one.
- **Its custody note:** bf-054's source hash includes TypedProbeX86.lean, which was written but uncommitted at that build.
  TLLiftPhi does not import it.
