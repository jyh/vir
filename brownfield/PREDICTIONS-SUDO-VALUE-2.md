# STATUS-vir row 546 stage V2: the fixed loop's VALUE at its exits, and the claim — predictions, BEFORE any proof

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`, after V1 (RESULTS-SUDO-VALUE-1, a1252d3).
**When this file is committed:** no V2 Lean exists, and no build has run on it. V1's file is not edited.

## The claim (pinned here, PRICE-SUDO-VALUE's)
`unesc_fixed_value (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int)`, with hypotheses:
- hsz: `(ofInt 64 size).toNat ≤ Lu`;
- L the least zero: 0 ≤ L < Lf, `ofInt 8 (ff (fr + L)) = 0`, `NoZ fr ff L`.

It concludes `Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostV fr ua Lf Lu ff v0 hU)`. With
U = (allU fr ff L).length and D = (ofInt 64 size).toNat:
- **U < D:** v0 = `pair (bool true) (int 0)` and hU = `put ua (allU ++ [0]) fu`;
- **D ≤ U:** v0 = `pair (bool false) (int 0)` and hU = `put ua (allU.take D) fu`.

## The predictions
| id | prediction |
|---|---|
| UW1 | **The claim closes** on exactly hsz and L's four facts, by V1's u1V at (t, o, P) = (0, 0, []) after block 0, with H9V and H11V discharged per case. It is on `[propext, Classical.choice, Quot.sound]` at most. |
| UW2 | **The case split is U < D, and each case has one VACUOUS premise.** When U < D, H9V cannot fire, since P ++ q = allU with q ≠ [] and P.length = D gives U > D. When D ≤ U, block 11's success arm cannot fire, since the room check false gives U < D. So room_ge and room_lt each close one contradiction. |
| UW3 | **NULL in the loop gives exactly allU.take D** from P ++ q = allU with P.length = D (one List lemma). NULL after the loop has t = U = D, so allU.take D = allU. |
| UW4 | **The success tail (block 13) needs one update lemma:** the ' ' at ua + t is overwritten by the NUL at the same cell, so `update (update g a 32) a 0 = update g a 0`. With put_snoc this gives put (allU ++ [0]). Both of block 13's arms (t = 0, and t ≠ 0 with its probe) close this way. |
| UW5 | **Size: 100–200 lines and 2–6 builds**, each `ticket P2`. No library, stepper or V1 change. |
| UW6 | **Reds, pinned to their lines AFTER the green and BEFORE their runs:** (a) the success value without the trailing NUL (`put ua allU fu`) fails at block 13; (b) the case split moved to U ≤ D fails at U = D (block 11's room check). |

**What would show this file wrong:** a hypothesis beyond hsz and L's four facts; an edit to V1; more than 200 lines or 6 builds; a
case whose value is not the one above.
