# RESULTS — STATUS-vir row 705, stage 3: p1's SrcInRange (PREDICTIONS-SUDO-P1-SRC, pinned a610766)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. **SrcUp and SrcTypedUp DRAFTED before the pin** (uncommitted, never built; the pin discloses it);
2. the pin, conditional on stages 0b and 2 (a610766);
3. SrcUp and SrcTypedUp committed, unedited from the drafts, before any build (b4521cb);
4. bf-407.

The condition was met before bf-407 ran: its chain started it only after bf-405 (stage 2) read `saltbuild EXIT=0`, and bf-401
(stage 0b) had.

**`Brownfield.SRCP.unesc_p1_cv_srcInRange` is GREEN at the FIRST build** (bf-407: `saltbuild EXIT=0`, 0 errors in both orders,
no `sorry`; SrcUp 36 s, SrcTypedUp 1.0 s).
- It states: on every store σ with `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`, p1's closed cap-var instance (sudo 1.9.5p1's
  VULNERABLE loop) evaluates in-range atoms at every configuration of its ⟶₂ run.
- `Brownfield.S2BS.up_srcInRange_typed` carries it onto the typed S2B instance.
- Both are on `[propext, Classical.choice, Quot.sound]`, as is every printed block lemma (y12R, y9R, y3B, y3R, y1R).

## Scored
| id | measured | verdict |
|---|---|---|
| PR1 | SrcRN, SrcR, SrcRS and the steppers are unchanged: the non-record files changed since 17bc9e7 are tools/cv_port.py only. | **HOLDS** |
| PR2 | The claim takes exactly `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`: **no user_args region, no size bound, no cell value and no NoBug.** The invariant `0 ≤ t ≤ o ≤ Lf`, read from the block map, carried both loops. | **HOLDS** |
| PR3 | One block per declaration: the 13 block lemmas (y0R … y12R, with blocks 1 and 3 as y1B/y3B) each walk one block; the two loops (y3R, y1R) walk nothing. **y12R, the default with its store and probe, fit the per-declaration budget without a cut.** That no `.prim .not` was DECIDED is a reading of vstepRSN's rule order, as in RESULTS-SUDO-D6-SRC, not a measurement. | **HOLDS** |
| PR4 | `up_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's three link lemmas, on the three axioms. | **HOLDS** |
| PR5 | **1 build** (≤ 4), `ticket P2`, on committed sources. No limit was raised. | **HOLDS** |
| PR6 | 0 edits to existing files; every printed lemma within the three axioms. | **HOLDS** |

## Warnings in SrcUp (linter, recorded rather than silenced; D6's SrcUv had the same kinds)
- "automatically included section variable(s) unused" in y12R, y11R, y10R, y3B and y2R (`include hf hLf` puts them in every
  signature); two unreferenced variable names in y3B (`h0`, `hoL`).
- "tactic does nothing" / "never executed" on y12R's `first` fallback (`srcR_ret (by hinr …)`) in both arms: the first
  alternative closed every goal.

## Reading
- **The vulnerable loop is in range on EVERY input**, not only on the domain: its bug is in WHICH byte block 9 copies after block 8's
  skip, not in how t and o move. So the B chain's fourth premise needs nothing from row 704's domain; only the value does.
- **D6's stage 3 practices carried a hand proof of a new program to green at the first build** (one block per declaration; jump
  states from T's term; the template's shapes). Row 585's stage 3 took 6 runs; D6's and p1's took 1 each.
- **Order.** The drafts preceded the pin. No build had run, so no prediction could have been fitted to a result, but the template's
  order (pin, then file) was not kept. Disclosed in the pin and here.
