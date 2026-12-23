# PREDICTIONS-MUSL-ITEM5-P5E — STATUS-vir row 860, P5e: each part of P5d's domain is necessary (pinned before its build)

Written 2026-12-07 by the 229th vir head on local branch `brownfield-layer` (parent 9d413703). **Pinned BEFORE any build of
these objects.** P5e is PRICE-MUSL-ITEM5 (a)'s fifth and last step (priced 40–100 lines, 1–2 builds). P5d
(RESULTS-MUSL-ITEM5-P5D, 8 of 8 HOLD) proved `dn_item5`: on `DNS.dnDom1` (END ∧ COPY), musl v1.1.1 and v1.1.2 satisfy the
SAME total triple. P5e shows that nothing in the domain can be dropped.

## What P5e states (Brownfield/DnItem5Nec.lean, hand-written; namespace Brownfield.DNV.Item5N)
- Scaffolding, all `abbrev`: `msgW`, `PreW`, `PostW` (DnItem5's message, precondition and post at a closed witness);
  `Item5At` (DnItem5's conclusion at one argument tuple), with `dnItem5_def : Item5.DnItem5 = ∀ …, … → dnDom1 … →
  Item5At …` by `rfl`; `HypAt` (every hypothesis of DnItem5 but the domain, with the witness store meeting the precondition
  and well formed); `OffAt … ends fits` (HypAt, the two clauses read `ends`/`fits`, v1.1.2's half holds, `¬ Item5At`).
- Three general lemmas: `two_posts` (a TOTAL triple and a partial one from one start: the `ret` the total triple reaches
  meets BOTH posts with ONE value; no determinism), `not_triple_of_val` (a version that RETURNS `o1` has no triple with the
  post of an `o2` whose i32 differs, read through `retI32`), `offAt_of` (v1.1.2's half is H3's `dn_total`).
- **`DnItem5Nec` and `dn_item5_nec : DnItem5Nec` (THE P5e STATEMENT),** four conjuncts, one per class:
  - OVERFLOW at D1 (census T1): `OffAt … true false`; `dnFitsS1` (room = space) at `dnBound end` is false; v1.1.1 has NO
    total triple for any post (`DNR.v1_refuted_D1`, a plain `Triple` over `DNR.P2`, met by `pre_conseq` with `sep_comm`).
  - CLAMP at D5 (census T4, 256-byte message, space 300): `OffAt … true false`; `dnFitsS1` at `dnBound end` is TRUE, so D5
    is IN the domain were its room space; ∃ r, r.1 = 256 ∧ v1.1.1's TripleH with post r (P5c's `dn1_claim` at `dnBound
    end`); the spec's value is −1.
  - BOUND at D6 (census T11, `[192, 1, 97, 0]`): `OffAt … false true`; ∃ r, `dnSpec1` at fuel end = some r ∧ r.1 = 2 ∧
    v1.1.1's TripleH with post r (dn1_claim at fuel END: past the bound, which is the class); the spec's value is −1.
  - HANG at D3 (census T2): `OffAt … false true`; v1.1.1's ⟶₂ run never stops (`DNH.v1_diverges_D3.2.2`); so it has NO
    total triple for any post (`TH.halts_not_diverges`).
- The two new stores D5, D6 are GENERATED (`tools/mk_dn_wit.py --p5e` → Brownfield/DnExpandWitP5E.lean: base at 0, dest at
  |msg|, 0xAA fill), their preconditions derived by `DNR.pre2` with every hypothesis `decide +kernel` (as GreenDnJ's D2/D4).
- At D5 every fact about the 256-byte message is decided on the message itself after one decided equation `msgD5_eq`
  (`msgW … = msgD5`); every heavy decision is TRUE; every value comparison (`ne5`, `ne6`) is a separate small decision
  after `rw` by the decided values (a seat card: no red ever falsifies a big decision).
- 11 `#print axioms` lines.

## The facts' values, READ before this pin (tools/dn_item5_nec.py, output tools/dn_item5_nec.out; never typed)
The tool reads each witness from object-MUSL/dn_census.py by tag and its native class from dn-census.out (run 3), and the
facts from tools/dn_spec.py's mirrors (v1.1.1's, P5a's, checked against native v1; v1.1.2's, S1a's), with a pattern per
class; rc 0 (0 failures); `--mutant swap` (D5 and D6 exchange their expected classes) rc 1 with 4 failures.
| witness | bound | ends | fits | fitsS1@bound | fitsS1@end | v1@bound | v1@end | v2 | native |
|---|---|---|---|---|---|---|---|---|---|
| D1 (T1) | 5 | True | False | False | False | 9 | 9 | −1 | OVERFLOW |
| D5 (T4) | 128 | True | False | True | True | 256 | 256 | −1 | CLAMP |
| D6 (T11) | 2 | False | True | True | True | None | 2 | −1 | BOUND |
| D3 (T2) | 1 | False | True | True | True | None | None | −1 | HANG |
(D1's mirror value 9 is the SPEC's: the spec has no dest bound; the TERM faults there, R's refutation.) T's own interpreter
from the generated stores (mk_dn_wit.py --p5e's print): D5 v1.1.1 DONE at step 17476 returning 256, v1.1.2 DONE at step
14181 returning −1; D6 v1.1.1 DONE at step 605 returning 2, v1.1.2 DONE at step 699 returning −1. Three axes agree on the
values the Lean decides (mirror, T's interpreter, and the native classes).

## Design readings (scored as P5E-6)
- **"Necessary" is stated as DnItem5's conclusion FAILING at a store that meets every other hypothesis,** not as "the two
  values differ": v1.1.2's half holds there (OffAt carries `dn_total`), so the failing half is v1.1.1's.
- **Each witness isolates ONE part:** OVERFLOW the COPY clause at room = space; CLAMP the 254 clamp (COPY holds at space at
  the domain's fuel); BOUND the bound (v1.1.1 ENDS, after it); HANG the end itself.
- **No determinism:** `two_posts` takes ONE run from the total triple's halting clause and reads both posts at its `ret`.
- **HANG is not "hang_pair_D3 as is"** (bank 228's wording): hang_pair_D3 pairs v1.1.1's divergence with v1.1.2's
  non-divergence; P5e needs "no total triple for v1.1.1", which is `halts_not_diverges` against `DNH.v1_diverges_D3.2.2`
  (hang_pair_D3's first conjunct, the same term). hang_pair_D3 itself is not cited.

## The red controls (attempts/DnItem5NecRed.lean, GENERATED by `tools/mk_dn_item5_nec.py --red`; `--red-check` reads `red cmp 0`)
Each changes ONE small fact; none falsifies a decision over the 256-byte message.
- **N1:** `not_triple_of_val` with v1.1.1's triple PARTIAL (`Triple` for `TripleH`): `two_posts` needs the halting clause.
- **N2:** the value route ported to D2 (census T6, IN the domain), D5 → D2, the values read from the mirrors (both 3;
  the generator REFUSES unless equal): `msgD2_eq`, `r2`, `r2_val` (= 3), `specD2` (= 3) green; `n2_ne2`'s final decision
  false.
- **N3:** `off_clamp_D5` with the COPY clause read `true`: `fits1D5` (`= false`) where `= true` is needed.
- **N4:** `off_bound_D6` with the END clause read `true`: `endsD6` (`= false`) where `= true` is needed.
Sites derived from the generated file by `tools/mk_dn_item5_nec.py --sites` (never typed):
`SITE n1_not_triple_of_val line 18 · n2_ne2 line 39 · n3_off_clamp_D5 line 43 · n4_off_bound_D6 line 47; SITES 4 ERRORS 4`.

## Predictions
| id | prediction |
|---|---|
| P5E-1 | bf-1019, `PRIO=P1 ./logged-build.sh bf-1019 Brownfield.DnItem5Nec`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, a `Built Brownfield.DnItem5Nec` line (and a `Built Brownfield.DnExpandWitP5E` line), 0 home paths. |
| P5E-2 | bf-1019 has exactly 11 axiom lines from `Brownfield/DnItem5Nec.lean:` (needle: that prefix plus `axioms`). Each reads `depends on axioms:` over a subset of [propext, Classical.choice, Quot.sound], or `does not depend on any axioms`. No `sorryAx`. Which subset each takes is not predicted. |
| P5E-3 | If P5E-1 fails, it fails in a PROOF or an elaboration detail, never a statement: every class's facts are the mirrors' (table above). The likeliest sites, in order: (a) a kernel decision at D5 past a limit (storeD5's `pre2` arguments over 256/300 cells, `preD5`'s Bytes, or the 6 spec/fits facts; DnSpec1's T4 examples set the precedent at maxRecDepth 200000); (b) the `retI32` pattern `.const (.bits .w32 x)`; (c) `pre_conseq (P := …)` in `not_v1_D1`; (d) `dn1_claim`'s eleven `_` in `v1_D5`/`v1_D6`. A defect of this text, repaired in a second build (within the price's 1–2). |
| P5E-4 | bf-1020, `PRIO=P1 ./logged-build.sh bf-1020 attempts/DnItem5NecRed.lean`, ends `saltbuild EXIT=1` with no abort. It has exactly 4 errors, by the union of both orders and by plain `grep -c error`: line 18 ×1 (N1: the message carries `mismatch`, case ignored); line 39 ×1 (N2: `is false`); line 43 ×1 and line 47 ×1 (N3, N4: `mismatch`). |
| P5E-5 | No other site reds in bf-1020: N2's ported `msgD2_eq`, `r2_val` (= 3) and `specD2` (= 3) are green (the mirror's D2 values hold in Lean), and N1's later `obtain`/`exact` lines are green (a failed application is logged and the rest proceeds). |
| P5E-6 | The design readings hold, scored from the green file's text and P5E-1: `two_posts` names no determinism lemma (no `det`, `hdet`, `step₂_det`); `not_v1_D3` names `DNH.v1_diverges_D3` and `halts_not_diverges`, and the file does not name `hang_pair_D3`; each witness's `OffAt` flags are the table's (ends, fits): D1 (true, false), D5 (true, false), D6 (false, true), D3 (false, true). |
| P5E-7 | 2 logs (bf-1019, bf-1020), within the price's 1–2 builds. LINES, MEASURED AT THIS PIN (not predicted): the green file is 316 lines by wc; its theorem blocks 124 lines and its def/abbrev blocks 45, by P5d's block rule (a declaration's first line through the next blank line). **Over the price's 40–100: a PRICE MISS, recorded now.** The price named neither the two new stores (storeD5/preD5/storeD6/preD6) nor the count/compare split per fact (12 small theorems), nor the OffAt scaffolding that states "every hypothesis but the domain" once. |
| P5E-8 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists exactly `brownfield/tools/mk_dn_wit.py` (the one edited file: the `--p5e` mode; its default and `--h` outputs regenerate DnExpandWit.lean and DnExpandWitH.lean byte for byte, cmp 0 at this pin). `tools/mk_dn_item5_nec.py --red-check` reads `red cmp 0`; `tools/open_census.py` reads 0 findings over the three Lean files; `tools/dn_item5_nec.py` rc 0 and `--mutant swap` rc 1. |

## What would show the design wrong
- A class's `OffAt` flag pair differing from the mirrors' (P5a's Lean `walk1`/`fits1` against the Python reading).
- N1 green: `not_triple_of_val` would not need the halting clause (a partial triple would refute a value: impossible on a
  diverging run, PRICE-MUSL-ITEM5's "partial is blind").
- N2 green: the value route would "refute" an in-domain store, contradicting `dn_item5`; a soundness finding.
- N3 or N4 green: the clause read would not be what the kernel decided.

## LIMITS
- L2 only; B1 assumed; MsgLen in v1.1.1's precondition (P5d's form).
- Necessity is shown by ONE witness per class (census T1, T4, T11, T2); it says each part of the domain cannot be dropped
  or weakened in the named way, not that the domain is the WEAKEST set on which part 5 holds (a store off the domain may
  still agree, e.g. a CLAMP case whose two values coincide; the census found none of the 2 CLAMP cases so).
- The witnesses' facts are kernel decisions at closed stores; the classes' patterns are the tool's, checked on 4 cases.
