# PREDICTIONS-TRIPLEH-H1 — STATUS-vir row 862 H1 WHOLE: the TripleH twin of every rule DnClaim's proof reaches (pinned before the builds)

Written 2026-12-07 by the 222nd vir head on local branch `brownfield-layer`, after the probe (PREDICTIONS/RESULTS-TRIPLEH-PROBE,
5 of 6 HOLD). **Pinned BEFORE bf-997, bf-998 and bf-999.** No build of the H1 draft of `Brownfield/TripleH.lean` or of its two
reds has run.

## Why
H2 regenerates GreenDnJ–J4's proof text against `TripleH` by renaming each rule to its twin; H1 must therefore twin every rule
that text reaches, and the macro it steps with. The probe showed a forward rule's halting half is the step its premises carry;
it forecast one exception, `step_back`, the backward rule (its twin needs a determinism premise).

## The objects
- **`Brownfield/TripleH.lean`** (328 lines by `wc -l`, 29 `theorem`s, 2 `def`s; import `Brownfield.S2B.StepW4` replaces
  `Brownfield.Stepper`, which it imports, so `det_letIte` and the plain letIte rules are in scope):
  - the probe's section, unchanged (lines of `TripleH` … `ld1H`);
  - THREE hand-written twins: `ret_rule'H` (halting by `Steps₂.refl`), `step_backH` (premise `hdet`, the plain rule has none;
    the halting half is `cases` on the run: length 0 makes e a `ret`, which `step₂_ret_none` refutes; otherwise `hdet` says the
    first step lands on e′), `letIteT_ruleH` (the plain continuation unfolds `Triple`; the twin's is `pre_pureH`);
  - SIXTEEN transcribed twins in the region `rules`, written by the new **`tools/mk_tripleh_twins.py`** from the plain text read
    by NAME (letRet, ite_true, ite_false, ldL, stR, freeR, mopR, ite_both, ite_cases, letIte_true, letIte_false, dispatch,
    dispatch_default, enter, enter_default, jump_congr), whole-identifier renames from one map (written to
    `tools/tripleh_rename.tsv` for H2), and ONE named edit (`jump_congrH` passes `det_app` to `step_backH`). Its `--selftest`
    reads 5 of 5; `--check` reads EQUAL on the pinned file;
  - the macros `vstepVH`, `vstepVJH`, `vrunVJH` in the region `macros`, by the same tool, each rule FULLY QUALIFIED
    (`Brownfield.TH.…`), each keyword renamed inside its strings too;
  - `witQ`, `witness_ret`, and **`witness_vrunVJH`**: `vrunVJH` on a closed term (a `letIteT` statement, then a `letRet`, then a
    `ret`). A macro is not elaborated until it is used, so without this the build would say nothing about the macros;
  - 29 `#print axioms` lines in the region `axioms`, one per `theorem` line (derived by the tool, not typed).
- **`attempts/TripleHRedBack.lean`** and **`attempts/TripleHRedMacro.lean`**, by the new **`tools/mk_tripleh_h1_reds.py`** (each
  needle once, exactly the planned lines differ, opened 'x'). One red per NEW SHAPE (the probe's red covers a forward rule):
  - back (3 lines, 96, 102, 246): `step_backH` without `hdet`: its binder dropped, `obtain rfl := hdet _ _ h1` → `skip`,
    `jump_congrH` no longer passes `det_app`. Printed site **103:18** (`hrest` in `exact ⟨a, σ', hrest⟩`);
  - macro (1 line, 275): `vstepVJH` names the PLAIN `Brownfield.SJ.letIteT_rule`. Printed site **294:8** (`witness_ret` in
    `exact witness_ret`).
- **`tools/tripleh_population.py`**: the rules DnClaim's proof reaches, DERIVED (a theorem whose statement holds `Triple`, named in
  GreenDnJ–J4's code or in a macro they invoke, to a fixpoint; comments and strings stripped). At the pin: 4 files, 316 rules
  indexed, macros expanded [vnorm, vomega, vrunVJ, vstepV, vstepVJ]; **17 reached, 0 MISSING**; H2's own 6 listed apart
  (dn_witness_D1, dn_witness_D4, goDn, goRDn, jDn, letIte_cases). Control `--drop mopR`: 1 MISSING, rc 1. Its first run read 1
  MISSING, `loop`, from a GreenDnJ2 COMMENT; the comment strip is the repair, recorded in its LIMITS.
- `tools/open_census.py Brownfield/TripleH.lean`: 0 findings, 31 declarations.

## Predictions
| id | prediction |
|---|---|
| H1-1 | bf-997, target `Brownfield.TripleH`, PRIO=P1, by `logged-build.sh`: `saltbuild EXIT=0`, 0 errors in both orders (and plain `grep -c error` 0), 0 `declaration uses 'sorry'`, 0 lines naming `(deterministic) timeout` or `maxHeartbeats`, a `Built Brownfield.TripleH` line. |
| H1-2 | bf-997 carries exactly **29** axiom lines naming `Brownfield.TH.`, none naming `sorryAx`, each "does not depend on any axioms" or a subset of `[propext, Classical.choice, Quot.sound]`. |
| H1-3 | Only after bf-997 reads EXIT=0, bf-998 `attempts/TripleHRedBack.lean` (audit, P1): `saltbuild EXIT=1` (no abort), exactly ONE error by the union of both orders, at **103:18**, its message containing `mismatch`. |
| H1-4 | Only after bf-997 reads EXIT=0, bf-999 `attempts/TripleHRedMacro.lean` (audit, P1): `saltbuild EXIT=1` (no abort), exactly ONE error by the union of both orders, at **294:8**, its message containing `mismatch`. |
| H1-5 | Cost against the price (H1: 150–300 lines, 2–4 builds): H1 green within 2 builds of record from this pin (bf-997 green counts 1; one repair allowed and reported), so with the probe's 1 the arc is at most 3 of record. The file is 328 lines, OVER the line range by 28 (a measurement at the pin, not a prediction: 29 axiom lines and 19 provenance docstrings are in it). |
| H1-6 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists exactly ONE file, `brownfield/Brownfield/TripleH.lean` (no other existing file edited), and `mk_tripleh_twins.py --check` reads EQUAL on the scored commit. |
| H1-7 | `tripleh_population.py` at scoring: 17 reached, 0 MISSING (no rule DnClaim's proof reaches is left without a twin), rc 0; its control still reads 1 MISSING. |

## What would show it wrong
- **H1-1 red in a TRANSCRIBED twin:** the rename is not enough for that rule (a proof that unfolds `Triple`, or a name the map does
  not cover). That is the price's first "would show wrong" item, met by a transcription; the repair moves the rule to the
  hand-written set and is reported as such.
- **H1-1 red in `witness_vrunVJH`:** a macro twin does not expand to its twins (a quotation that does not resolve
  `Brownfield.TH.…`, or a side condition the closed term does not meet). The witness, not the twins, may be what is wrong: read
  which alternative stopped.
- **H1-1 red in `step_backH`:** the `cases` on a run whose start is `(e, σ ⊎ σf)` does not unify (the refl case needs e := ret a).
- **H1-3 with the error elsewhere, or more than one:** the twin's proof does not depend on `hdet` where it says it does. **H1-4
  green, or erroring away from 294:8:** the witness does not depend on the macro's resolution to the twin (the check the macro
  red exists to make would then be blind).
- **The limits:** H1 twins what DnClaim's proof REACHES (H1-7), plus `ite_both` and `dispatch*` that the price named or `enter*`
  need; it does not twin `vstep`/`vrun`/`vrunV` (0 uses in GreenDnJ–J4) or `allocL` (no alloc on the path). The witness drives
  2 of vstepVJH's 11 alternatives; the other 9 are exercised by H2's builds, not here. No footprint guard (rule lemmas, one
  six-node closed term).
