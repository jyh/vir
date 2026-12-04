# PREDICTIONS — STATUS-vir row 705, stage 3: p1's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`. It is CONDITIONAL on stages 0b and 2 going green, as
PREDICTIONS-SUDO-P1-STATICS is; at this pin no build of 0b, 1 or 2 has finished. Row 586's stage 3 (PREDICTIONS-SUDO-D6-SRC,
RESULTS-SUDO-D6-SRC: green at its FIRST build, bf-278) is the template, with its three practices: one block per declaration, jump
states read from T's own term before writing, and no single-step theory before a measurement.

**ORDER, DISCLOSED (a deviation from the template's):** the two Lean files below were DRAFTED before this pin was written. They
were uncommitted and never built when it was written, and this pin is committed before them. Their line counts below are measured
from the drafts. No prediction below was revised after reading any build output: none had run.

## What the block map shows (T's term: `python3 -I tools/block_map.py object-SUDO/unescape_packed.O0.ll --layer --no-default
## --movechk --cap-var`, read before the drafts)
- **State:** (tag, sz, kk, sa, ka, t, o, CAP_user_args, CAP_from, 0), which is `sP`. t is to's offset into user_args and o is
  from.addr's offset into from. There is no retval slot and no null flag (D6 had both).
- **13 tags** (0–12). The map prints 14 headers because the last block, for.end, begins with an eq guard: the known split
  (block_map's docstring, row 610). **14 loads, 8 stores, 2 `.prim .not` conditions** (blocks 1 and 3). Blocks 4–7 have data
  conditions that are `.var`s. The movechk guards are `eq [o+1, 0]` (blocks 8, 9, 11), `eq [t+1, 0]` (blocks 9, 10) and for.end's
  `eq [t−1, 0]`.
- **Every increment of t comes with an increment of o:** block 9 does (t+1, o+1); block 10 does t+1 and block 11 then o+1; block 8
  does o+1 only. So **0 ≤ t ≤ o ≤ Lf** holds at blocks 1 and 3 from from's loads alone, on every path, the bug's path included (the
  bug is in WHICH byte block 9 copies after block 8's skip, not in how t and o move).
- **One measure bounds both loops:** every outer pass loads from[o] at block 3 (o < Lf) and adds 1 to o at block 11.

## The object
- **SrcRN is reused UNCHANGED** (`inR_not_const` and `vstepRSN`/`vrunRSN`, row 586).
- **`Brownfield/S2B/SrcUp.lean`** (namespace `Brownfield.SRCP`, 221 lines): `SRUp R ua fr n sz kk sa ka t o`, `goR`, `goRR` (into
  stage 0b's `upRet` by `up_default`) and `jR` over `FatUp`. ONE declaration per block: y12R, y11R, y10R, y9R, y8R, y7R, y6R, y5R,
  y4R, y3B, y2R, y1B, y0R. Each takes its successors as hypotheses and is walked by `vrunRSN`. y12R, the default, is D6's y17R and
  y18R in one block: the store at t − 1, its probe only when t ≠ 1 (`by_cases`, as d12V), then the `ret`. The inner loop is y3R and
  the outer loop y1R, each by strong induction on (Lf − o).toNat. Then **`unesc_p1_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedUp.lean`** (20 lines): `up_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage
  2's `up_frag_eUp'`, `up_frag_typed` and `up_lowerT_link`.

## The claim
`unesc_p1_cv_srcInRange (ua fr size k : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
SrcInRange (UP.eUp' ua size fr k, σ)`. These are D6's hypotheses exactly.

## Predictions
| id | prediction |
|---|---|
| PR1 | **No new rule:** SrcRN, SrcR, SrcRS and every stepper are reused unchanged. |
| PR2 | **The claim is GREEN with exactly the hypotheses above:** no user_args region, no size bound, no cell value, and **no NoBug**: the vulnerable loop's run is in range on every input, because its offsets move as D6's do. |
| PR3 | **One block per declaration, and every negated test split.** No declaration walks two blocks' memory ops. Blocks 1 and 3 are split by `inR_not_const`; no `.prim .not` is decided. The movechk guards are decided from `0 ≤ o` / `0 ≤ t` in context, and for.end's from `t = 1` / `t ≠ 1`. **y12R fits the per-declaration budget without a cut** (its longer arm has 2 memory ops; m2's default needed a cut at its tenth step, bf-328). |
| PR4 | `up_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about p1 is added. |
| PR5 | **Budget:** ≤ 4 builds at P2 on committed sources (D6's stage 3: 1). A walk over 200,000 heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ (the error line and the block's code from the map), and a heartbeat red gets a `#count_heartbeats` probe before a theory. |
| PR6 | **0 edits to existing files.** The stage only adds files. Every printed lemma is within `[propext, Classical.choice, Quot.sound]`. |

Build: `PRIO=P2 ./logged-build.sh bf-407 Brownfield.S2B.SrcTypedUp` on committed sources, after bf-401 and bf-405 read green.

## What would show this file wrong
- a block that needs a cell VALUE, a user_args fact or the domain (NoBug) to stay in range;
- the invariant t ≤ o failing at a hand-off (a t increment with no o increment that I misread from the map);
- a negated test that has to be DECIDED for the measure;
- a hypothesis beyond PR2's, or any axiom beyond the three;
- a raised heartbeat limit;
- this file edited after SrcUp is committed, except a dated addendum for a red at stage 0b or 2.
