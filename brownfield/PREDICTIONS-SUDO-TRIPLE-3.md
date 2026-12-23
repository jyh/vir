# STATUS-vir row 543 stage 3: the reds in the term (TLRefute's route) — predictions, pinned BEFORE any Lean

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`, after stages 1 and 2 (4e48616).
**When this file is committed:**
- no stage-3 Lean exists, and no build has run;
- the terms for p1 and m1 are NOT yet generated (p2's and m2's are: TL_unesc_fixed_mc, TL_unesc_m2_mc);
- the step figures below come from T's reference interpreter (tools/sudo_stage3_steps.py, output
  object-SUDO/T543-stage3-steps.out), never from a kernel run.

## The route (Refute.lean / TLRefute.lean, unchanged)
A triple for the term gives, through `s1_nostick` with the term's `Fragment.ok` and `lowerT` lemmas (each `rfl`, as
TLLift's), that the S1 run from any store satisfying the precondition never sticks outside `done`. A kernel-evaluated
`runIR N` from ONE concrete store that does satisfy it, and that sticks there, contradicts the triple. Each refutation reads
`¬ Triple (RegionAt 0 Lf ff ∗ RegionAt Lf Lu fu) (raiseT (tl_… Lf size 0)) Q`, for every Q, where:
- ff holds the witness's bytes from main_sudo.c;
- fu holds zeros;
- from is at cap 0 and user_args at cap Lf, as two allocs in that order place them.

## The witnesses and what T's interpreter measured (`--layer --no-default --movechk`)
| claim | file, witness | precondition that HOLDS there | T's interpreter |
|---|---|---|---|
| p1 refuted on W1 | p1, `\` NUL (Lf = 2), size = Lu = 2 | stage 1's: hsz (2 ≤ 2), hnul (k = 1). So **stage 1's statement is FALSE for p1** | stuck at step 70, `load index fault p=0 i=2` (from[2]) |
| p1 refuted on W2 | p1, `\` NUL `AAAAA` (Lf = 7), size = Lu = 2 | stage 1's (k = 1) and stage 2's (k + 1 = 2 ≤ 2) | stuck at step 130, `load index fault p=7 i=2` (to's probe at user_args[2]) |
| m1 refuted on W1 | m1, as p1 on W1 | stage 1's | stuck at step 85, from[2] |
| m2 refuted on W3 | m2, `a` NUL (Lf = 2), size = Lu = 1 | hnul (k = 1), but NOT stage 2's sizing (k + 1 = 2 > 1) | stuck at step 55, `load index fault p=2 i=1` (to's probe at user_args[1]) |
| controls | p2 on W0–W3 | stage 1's | done at steps 271, 124, 124, 107 |

## The predictions
| id | prediction |
|---|---|
| SR1 | **Four refutations close:** p1 on W1, p1 on W2, m1 on W1 and m2 on W3. Each is by kernel evaluation of `runIR 400` (400 is set here, above the largest interpreter step, 271), each sticking where the table says, each on `[propext, Classical.choice, Quot.sound]` at most. |
| SR2 | **The controls:** p2's run on each of W0–W3 finishes (`done`) within 400. So the stuck runs are the files', not the stores'. |
| SR3 | **The store is built from the empty store by two allocs and the witness's nonzero cells written by L2's store**, with RegionAt shown for the updated function. **One new store lemma at most** (RegionAt after a store at a cell in the region). No library file changes. |
| SR4 | **Together with stages 1 and 2:** stage 1's two-hypothesis statement is FALSE for p1 and for m1 (W1 meets it). Stage 2's statement is FALSE for p1 (W2 meets it). m2 is safe exactly as far as the caller's sizing goes (W3 drops it). That is SI5(c) and SI6 in the term. |
| SR5 | **Size: 120–260 lines and 3–8 builds** (the price's stage 3 was 80–200 lines; the store construction is new). Every build at P2. |

**What would show this file wrong:** a kernel run that disagrees with T's interpreter on a cell above; a stuck control; a library
change.
