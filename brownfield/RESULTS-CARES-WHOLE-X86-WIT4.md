# RESULTS-CARES-WHOLE-X86-WIT4 — STATUS-vir row 807 (b): the whole of c-ares's x86 statements grounded at one instance up to the source run

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-CARES-WHOLE-X86-WIT4 at
516b0526 (before bf-860). **5 of 6 HOLD; P2 is FALSE in one clause, a prediction about the log, not about the proof.**

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS | bf-860 (target `Brownfield.S2B.X86WitW4`, ticket P1): `saltbuild EXIT=0`. Errors 0 in each order, 0 `declaration uses 'sorry'`, 0 lines naming a timeout or maxHeartbeats. `Built Brownfield.S2B.X86WitW4`. 17.1 s from the log's start to its end |
| P2 | **FALSE in its second clause** | The first clause HOLDS: X86WitW4's 5 axiom lines are each `[propext, Classical.choice, Quot.sound]`. The second is FALSE: bf-860 also carries StoreUnion's 7 lines (`Replayed Brownfield.S2B.StoreUnion`), each the same three. I predicted 0 from my card, which was drawn from row 680's W7 ("in-tree does not replay"). This in-tree build replayed an import that an audit build had compiled. The card is corrected (its ADDENDUM): an import's lines are predicted neither present nor absent |
| P3 | HOLDS | bf-861 (RedL): `saltbuild EXIT=1`, exactly ONE error in each order, at 260:11. `decide` proved false `lay4.env0.toNat + 8 * [the eight words].length ≤ lay4.envTop.toNat` |
| P4 | HOLDS | bf-862 (RedS): `saltbuild EXIT=1`, exactly TWO errors in each order, at 320:27 and 329:27. `decide` proved false `↑Lc4 = 1 + 18 + if BitVec.ofInt 32 0 = 0#32 then 0 else 11`, once per application |
| P5 | HOLDS | `git diff --diff-filter=MDR --name-only 516b0526^ 516b0526` printed nothing |
| P6 | HOLDS | 7 logs: bf-856 to bf-859 probes, bf-860 to bf-862 of record. The price said 3 to 5 |

## What stands
- **GENERIC (StoreUnion, blob 32fd5086d82b):** one-region stores and unions of apart stores are WF, Placed and CellsInR, and
  the parts are disjoint. A store with k regions is k − 1 unions, with no per-pair hand proof. Measured from each file's
  store heading to its layout heading: X86WitEj's two-region store is 132 lines (110 nonblank), and X86WitW4's four-region
  store is 70 lines (57 nonblank), every fact an instance of the generic lemmas.
- **At `eTyWj 1 1 4660 1 0` on "a" (X86WitW4, blob 8faba7cdda1a):** `cares_whole_x86j_value_w4` and `cares_whole_x86j_out_w4`
  discharge all 34 named premises of each statement: the store, the layout, the machine and the code facts. Each is now a
  statement about the source run alone, `Steps₂ (instL 0 [call, buflenp, bufp, name] …, σ4 ⊎ ∅) (.ret a, σ') →
  Atom.eval a = some w → …`.
- **Two shapes kept the layout and machine small.** First, ONE range fact for the live cells replaces a per-cell
  enumeration (23 cells here). Second, zero cells are left unwritten, because x86lean's memory reads 0 where nothing was
  written. The machine writes 12 words (`mem4`'s `writeN` count). X86WitEj's pattern, which writes every live cell, would
  write 34 here: 3 driver words, 23 live cells and 8 argument words.

## What this does NOT give
- **The whole's x86 statements are not yet CLOSED.** The source run, part (c), remains. Row 807 step 1 counted 1,789
  source steps with a 64-cell call region. The statement fixes the region at 19 cells (`hLc`, P4's red), and the count at
  σ4 is UNMEASURED. (c) begins with one interpreter count at σ4.
- **Part (a), the walk, is not a premise of either statement.** In adler's witness it removes the resource-exit branch
  (X86WitAdj:111), a stronger corollary. For c-ares it is optional, after (c).
