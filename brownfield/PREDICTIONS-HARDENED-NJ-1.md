# PREDICTIONS — STATUS-vir row 760: the HARDENED `p1_value_needs_domain` (the no-bug clause is still necessary over `eUpj'`)

Pinned 2026-12-05 by the 181st vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any build of it. Row 756's `unesc_item5_j` (Item5J.lean) carries row 704's no-bug clause. The plain file proves that clause
necessary (`p1_value_needs_domain`, GreenUnescD6P1V, by `p1_refuted_V2` over T's plain term); RefuteJ's `p1_refuted_V2j` is over
the hardened `_mcj` term, NOT the cap-var instance `eUpj'` that `unesc_item5_j` is about. This row refutes over `eUpj'` itself.

## Measured before the pin (not predictions)
- **The probe** (attempts/NeedsDomainJProbe.lean, bf-657, audit, `saltbuild EXIT=0`): `Fragment.ok (eUpj' bV2.length LuV2 0 kV2)`
  = true; the run of `lowerT (eUpj' …)` on `wst bV2 LuV2` is first stuck at the plain refutation's own probe (cap bV2.length,
  index 4) at fuel **357**, and stuck there at the plain fuel 500; controls: the `_mcj` term's first stuck fuel **297** (RJ-1's
  figure, reproduced), and V3 (the no-bug input) FINISHES over `eUpj'` at fuel 800.
- **The dry derivation** (tools/mk_needs_domain_j.py, committed with this pin). Each output declaration is a source declaration
  under replacements whose counts the tool asserts and prints (19 replacements, each ×1 except the run's `(.run … [] [], σ)` ×2):
  `refute_of_stuck_e` = RefuteUnesc's `refute_of_stuck` for any `e : Tm₂` and precondition `P` (its lift equation removed; the S1
  run is of `lowerT e`, RefuteCrc32Cv's route for a cap-var term); `frag_upj`, `p1V2cvj`, `p1_refuted_V2cvj` = RefuteJ's
  `frag_ppj`, `p1V2j`, `p1_refuted_V2j` over `eUpj'`; `P1ValueNoBugClauseJ`, `p1_value_needs_domain_j` = the plain pair under
  mk_item5_j's DERIVED term map (eUnescPackedP1 → eUpj'), the hbyte premise PARENTHESISED as the last premise (the first dry run
  left it bare, so its `∀ j` would have scoped over the Triple: caught on the dry file), its argument at V2 from mk_item5_j's
  checked template (9 cells, read from bV2's `def`).
- **tools/open_census.py over the dry file: 0 findings.**
- Axioms on record: `p1_refuted_V2j` and `p1_value_needs_domain` (bf-657) and RefuteCrc32Cv's `zrunCv` (bf-203, a `decide` over a
  cap-var term's lowering) on [propext, Classical.choice, Quot.sound]; `refute_of_stuck` and `p1V2j` have no line in any log.

## The object (this pin)
`Brownfield/NeedsDomainJ.lean` (100 lines, namespace Brownfield.NDJ) by `python3 -I tools/mk_needs_domain_j.py`.

## Predictions
| id | prediction |
|---|---|
| NJ1 | The committed NeedsDomainJ.lean is the dry run byte for byte (`cmp`). |
| NJ2 | ONE build (target `Brownfield.NeedsDomainJ`) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming NeedsDomainJ.lean; `p1_refuted_V2cvj` and `p1_value_needs_domain_j` on exactly [propext, Classical.choice, Quot.sound] (their twins' lines); `refute_of_stuck_e` and `p1V2cvj` on a subset of those three (no twin line on record; the build's lines are the reading). |
| NJ3 | **The red** (attempts/NeedsDomainJMutF.lean, audit): the fuel 500 → 356 at BOTH its uses (`p1V2cvj`'s run :54 and `p1_refuted_V2cvj`'s argument :60), one below the probe's boundary 357: **ONE error, at :55:2** (`p1V2cvj`'s `decide`: the proposition is false at 356); `p1V2cvj`, `p1_refuted_V2cvj` and `p1_value_needs_domain_j` read `sorryAx`; `refute_of_stuck_e` does not. |
| NJ4 | Budget ≤ 4 logs at P2 including the probe (bf-657; then the green, the red, one spare). No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
an error anywhere in the green build (the stuck run over `eUpj'` not stuck at 500, a lift-free `refute_of_stuck_e` that does not
check, the hbyte argument not meeting the premise); the red erring at a site other than :55:2 or more than once; an axiom beyond
the three; this file edited after the object exists, except an addendum.
