# PREDICTIONS-TRIPLEH-H2 — STATUS-vir row 862 H2: DnClaim's proof REGENERATED against `TripleH` (pinned before the builds)

Written 2026-12-07 by the 223rd vir head on local branch `brownfield-layer`, after H1 whole (RESULTS-TRIPLEH-H1, 6 of 7 HOLD).
**Pinned BEFORE bf-1000, bf-1001, bf-1002 and bf-1003.** No build of the four twins or of the three attempts files has run.

## Why
PRICE-MUSL-ITEM5 (b), H2: GreenDnJ, J2, J3, J4's proof text regenerated against `TripleH` by an alignment script, never
retyped; hand edits only where a proof unfolds `Triple` (priced 0–40 hand lines, 2–5 builds). H1 twinned every rule that text
reaches (17 of 17) and the stepper macro. If H2 is green, the proof of DnClaim's TOTAL twin `DnClaimH` exists (`dn_claim` in the
twin namespace); H3 states it as `dn_total` and adds the D3 pair.

## The objects
- **`tools/mk_dn_tripleh.py`** (new, 322 lines; `--selftest` 5 of 5). It reads the four plain files, splits them into top-level
  commands, and REGENERATES only the declarations that reach `Triple`:
  - RENAME: H1's map `tools/tripleh_rename.tsv` (28 rows under its header) and the stepper's keywords (`vrunVJ`, `vstepVJ`, `vstepV`, from
    `mk_tripleh_twins.KEYWORDS`), whole identifiers only, by `mk_tripleh_twins.rename()` (one tokeniser for H1 and H2);
  - H2's OWN rows, DERIVED (a declaration whose statement holds `Triple`; a def's whole text): **8**, written to the new
    `tools/tripleh_rename_h2.tsv`: DnClaim, TDn, goDn, goRDn, jDn, letIte_cases, dn_witness_D1, dn_witness_D4, each `<name>H`.
    The bank's list named seven; the derivation adds `DnClaim` (a def: its `Triple` is after the `:=`, which a statement-only
    reading misses);
  - SELECTION, derived: a declaration whose code holds a token of the map or the name of a declaration already selected, in
    file order (Lean declares before use, so one ordered pass is the fixpoint): **46** of the four files' declarations
    (GreenDnJ 8, J2 4, J3 23, J4 11). The other declarations (arithmetic lemmas, defs, the closed stores' `decide +kernel`
    runs, `eDn_eq`) are reused by IMPORT and not re-elaborated;
  - NAMESPACE: `Brownfield.DNV.Tot`, NESTED in the plain `Brownfield.DNV`. A name the text does not rename (`d31`, `walk7`,
    `entry3`, `preD1`, `dn_chain`, …) resolves as it did in the plain file, innermost namespace first; a twin with the same
    name shadows its plain declaration. `open Brownfield.TH (…)` lists exactly the TH names each file's text uses (derived);
  - REFUSALS: a regenerated declaration with a surviving `Triple`, plain rule or plain keyword token in its code; text at
    column 0 that is not a command; a docstring or `set_option … in` with no declaration after it.
- **The four twins** (generated, `--check` EQUAL; blobs by `git hash-object`, 12 hex):

  | file | from | lines | theorems | defs | `#print axioms` | blob |
  |---|---|---|---|---|---|---|
  | `Brownfield/GreenDnJH.lean` | GreenDnJ.lean | 94 | 6 | 2 | 6 | a243afa67255 |
  | `Brownfield/GreenDnJH2.lean` | GreenDnJ2.lean | 110 | 4 | 0 | 4 | 22e6d19dbdab |
  | `Brownfield/GreenDnJH3.lean` | GreenDnJ3.lean | 385 | 23 | 0 | 23 | e3b6b682f0ac |
  | `Brownfield/GreenDnJH4.lean` | GreenDnJ4.lean | 177 | 11 | 0 | 11 | 9c0371e67c56 |

  Each imports its plain file and the previous twin (the first imports `Brownfield.TripleH`). **Hand lines: 0.** The price's
  hand-edit case (a proof that unfolds `Triple`) has no instance: no `unfold Triple`, `intro σ σf` or `fun σ σf` in
  GreenDnJ*.lean (grep at the pin), and the generator's census shows `Triple` only in the eight OWN declarations' statements.
- **`tools/mk_dn_tripleh_reds.py`** (new, 129 lines) and its three attempts files, one red per NEW SHAPE H2 adds:
  - **rule** `attempts/GreenDnJHRedRule.lean` (94 lines, blob ae1a49094586): GreenDnJH.lean with ONE line changed, line 65,
    block 4's `· exact jDnH H6 rfl rfl` → `· exact jDn H6 rfl rfl` (the PLAIN jump helper; H6 is a total `TDnH`). Printed site
    **65:14** (the token `H6`). It shows the regenerated proofs stand on the twin rules;
  - **shadow** `attempts/GreenDnJHRedShadow.lean` (25 lines, blob 5ee865c851e4): `dM1`'s twin text, read by NAME from
    GreenDnJH3.lean with that file's section variables, in a SIBLING namespace `Brownfield.DNV.Sib`, importing GreenDnJH and
    opening `TDnH` from the twin namespace. `d31` then resolves to the PLAIN `Brownfield.DNV.d31`. Printed site **19:2** (the
    `exact` keyword of `exact d31 …`: H1's per-form table, an `exact` whose term's TYPE mismatches errs at the keyword);
  - **ctl** `attempts/GreenDnJHShadowCtl.lean` (25 lines, blob da02089a0d05): the same file in the NESTED namespace
    `Brownfield.DNV.Tot`. ctl and shadow differ in exactly 3 lines (6 `namespace`, 23 `end`, 25 `#print axioms`). It shows the
    nesting is what makes an unrenamed name mean the twin.
- **`tools/open_census.py`** on the four twins: **0 findings**. On all seven files: 9 REDECLARED, all in two audit copies
  (GreenDnJHRedRule's 8 declarations repeat GreenDnJH's; GreenDnJHShadowCtl's `dM1` repeats GreenDnJH3's). Neither copy is
  imported by any module, and neither imports the file it repeats, so no build sees both. This is by construction, not a
  collision.
- `tools/tripleh_population.py` at the pin: 17 reached, 0 MISSING, rc 0. `tools/mk_tripleh_twins.py --check`: EQUAL.

## Predictions
| id | prediction |
|---|---|
| H2-1 | bf-1000, `PRIO=P1 ./logged-build.sh bf-1000 Brownfield.GreenDnJH4` (it builds the four twins): `saltbuild EXIT=0`; 0 errors in both orders (and plain `grep -c error` 0); 0 `declaration uses 'sorry'`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; one `Built Brownfield.GreenDnJH` line for each of the four twins (4 lines). |
| H2-2 | bf-1000 carries exactly **44** axiom lines naming `'Brownfield.DNV.Tot.` (6 + 4 + 23 + 11, one per `#print axioms` line of the four twins), none naming `sorryAx`, each "does not depend on any axioms" or a subset of `[propext, Classical.choice, Quot.sound]`. |
| H2-3 | **0 hand lines**: at scoring, `mk_dn_tripleh.py --check` reads EQUAL on the scored commit (the four twins and `tripleh_rename_h2.tsv` are a fresh generation of the plain files). The price allowed 0–40. |
| H2-4 | Only after bf-1000 reads EXIT=0, bf-1001 `attempts/GreenDnJHRedRule.lean` (audit, P1): `saltbuild EXIT=1` (no abort); exactly ONE error by the union of both orders, at **65:14**, its message containing `mismatch`. |
| H2-5 | Only after bf-1000 reads EXIT=0, bf-1002 `attempts/GreenDnJHRedShadow.lean` (audit, P1): `saltbuild EXIT=1` (no abort); exactly ONE error by the union of both orders, at **19:2**, its message containing `mismatch`. |
| H2-6 | Only after bf-1000 reads EXIT=0, bf-1003 `attempts/GreenDnJHShadowCtl.lean` (audit, P1): `saltbuild EXIT=0`; 0 errors in both orders; exactly 1 axiom line naming `'Brownfield.DNV.Tot.dM1'`, a subset of `[propext, Classical.choice, Quot.sound]`. |
| H2-7 | Cost against the price (H2: 0–40 hand lines, 2–5 builds): green at bf-1000, the first build of record (one repair allowed and reported, so at most 2). The three audits are controls and are not counted. |
| H2-8 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists NO file: H2 edits no existing file. Everything it adds is new: the two tools, the map, the four twins, the three attempts files, this page, RESULTS and the logs. |

## What would show it wrong
- **H2-1 red in a regenerated proof:** the rename alone does not carry that proof. The candidates are a tactic that sees
  through `Triple` (none were found at the pin, so this would be a miss in the grep) or a stepper alternative whose twin
  behaves differently on this term (H1's witness drove only two of the alternatives). The repair is a NAMED post-rename edit in
  the generator, as H1's `jump_congrH` had, and it counts as hand lines against H2-3. H2-3 is then FALSE and reported so.
- **H2-1 red at an unrenamed name:** the nesting did not make it resolve to the twin. Read which declaration Lean picked (the
  error names it) before touching the namespace.
- **H2-4 at another column (the `exact` keyword, 65:4):** the argument check did not run first. This is a column-only miss of
  the kind H1-4 recorded.
- **H2-6 red:** the shadow pair does not isolate the namespace. The control's text is then wrong, not the twins.

## Order
bf-1000 first. bf-1001, bf-1002 and bf-1003 run only after bf-1000 reads EXIT=0, each in the foreground at P1. After those, the
RESULTS page, then H3 (`dn_total` and v1.1.2's return at D3 beside `v1_diverges_D3`).
