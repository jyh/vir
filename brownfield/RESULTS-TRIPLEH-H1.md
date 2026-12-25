# RESULTS-TRIPLEH-H1 — STATUS-vir row 862 H1 WHOLE, scored against PREDICTIONS-TRIPLEH-H1 (pinned at 2b8b9609)

Scored 2026-12-07 by the 222nd vir head on local branch `brownfield-layer`. Three logs of record, bf-997 (green), bf-998 and
bf-999 (the two reds), no probe and no repair, all PRIO=P1 with an idle queue (02:07:00 to 02:07:25 PST by `date` around the
calls). **6 HOLD, 1 PART FALSE (H1-4: the macro red's column).** H1 is done: every rule DnClaim's proof reaches has a total twin,
and the macro H2 steps with resolves to them.

| id | verdict | evidence |
|---|---|---|
| H1-1 | HOLDS | bf-997 (target `Brownfield.TripleH`, ticket P1): `saltbuild EXIT=0`; errors 0 file-first, 0 error-first, plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.TripleH (4.3s)`. Green FIRST TIME, the hand-written three included. Three `This simp argument is unused` warnings, at 199:53, 202:54 and 218:52, all inside the transcribed `dispatchH`/`dispatch_defaultH` (the plain proofs' own `simp [S₂, Const.toBool]` text) |
| H1-2 | HOLDS | bf-997: exactly 29 axiom lines naming `Brownfield.TH.`, all 29 `[propext, Classical.choice, Quot.sound]`, 0 naming `sorryAx` |
| H1-3 | HOLDS | bf-998 (`attempts/TripleHRedBack.lean`, audit, P1): `saltbuild EXIT=1`, no abort; exactly ONE error by the union of both orders (1 file-first, 0 error-first; plain `grep -c error` 1), at **103:18** as predicted: `Application type mismatch: The argument hrest has type Steps₂ c'✝ (Tm.ret a, σ') but is expected to have type Steps₂ (e', σ ⊎ σf) (Tm.ret a, σ') in the application Exists.intro σ' hrest`. Without `hdet` the run's first step lands on an UNKNOWN successor `c'✝`, which is the backward rule's whole difficulty |
| H1-4 | PART FALSE | bf-999 (`attempts/TripleHRedMacro.lean`, audit, P1): `saltbuild EXIT=1`, no abort; exactly ONE error by the union of both orders (1 file-first, 0 error-first; plain 1), on line 294 as predicted, its message `Type mismatch` (contains `mismatch`), but at column **2**, not 8: Lean places `exact`'s type mismatch at the `exact` KEYWORD, not at the term. The mechanism is the predicted one: the expected type it prints is the witness's UNSTEPPED term (`Tm.letE tunit (Tm.ite (Atom.const (Const.bool true)) …) …`), so with the plain rule in `vstepVJH` the macro made no step at all |
| H1-5 | HOLDS | H1 green in ONE build of record from the pin (bf-997), so the arc is 2 of record with the probe (price 2–4). 328 lines (price 150–300; over by 28, measured at the pin: 29 axiom lines and 19 provenance docstrings) |
| H1-6 | HOLDS | `git diff --name-only --diff-filter=MDR 2b8b9609^..HEAD` at scoring lists exactly `brownfield/Brownfield/TripleH.lean`; `mk_tripleh_twins.py --check` reads `EQUAL (the regions are a fresh generation)` |
| H1-7 | HOLDS | `tripleh_population.py` (logs/tripleh-population-h1.out): 17 reached, 0 MISSING, rc 0; the control `--drop mopR` reads 1 MISSING (mopR) |

Not predicted, recorded: the failed declarations print `sorryAx` in exactly their dependents, bf-998 in `step_backH` and
`jump_congrH` (its one user), bf-999 in `witness_vrunVJH` only. `open_census.py` over both reds (logs/open-census-tripleh-h1-reds.out):
62 findings, all `REDECLARED`, 31 per red, each the module's own name, by construction (a red does not import the module); over
the module (logs/open-census-tripleh-h1.out): 0 findings, 31 declarations.

## What H1 found
- **The transcription held for all sixteen.** No transcribed twin needed a hand edit beyond the one named in the generator
  (`jump_congrH` passes `det_app`). The price's first "would show wrong" item (a rule whose halting half needs more than its
  Triple proof and a forward run) is met only by `step_back`, as the probe forecast, and its extra cost is one premise its
  one caller already holds.
- **Three rules are hand-written, each for a reason the plain text shows:** `ret_rule'` (a `ret` has halted: `Steps₂.refl`),
  `step_back` (backward: `cases` on the run, `step₂_ret_none` for length 0, `hdet` for the first step), `letIteT_rule` (its plain
  continuation unfolds `Triple`; `pre_pureH` replaces it).
- **The population differs from the price's list and the bank's.** DnClaim's proof reaches 17 rules (derived); `ite_both`,
  `vstep`/`vrun` are not among them (twinned anyway for `ite_both`, as the price named it; `vstep`/`vrun` not twinned).

## For H2
The rename map is `tools/tripleh_rename.tsv` (plain → twin, 28 rows by `tail -n +2 | grep -c .`, including `Triple` → `TripleH` and the qualified
`Brownfield.SJ.letIteT_rule`); the macro keywords are `vstepV` → `vstepVH`, `vstepVJ` → `vstepVJH`, `vrunVJ` → `vrunVJH`. H2's
own Triple-stated declarations (from the census): `dn_witness_D1`, `dn_witness_D4`, `goDn`, `goRDn`, `jDn`, `letIte_cases`, plus
the `def` `TDn`. Their twins come from the regenerated proof text, with a hand edit only where a proof unfolds `Triple`.

## Limits
The witness drives 2 of `vstepVJH`'s 11 alternatives (`letIteT_ruleH`, `letRet_ruleH`); the other 9 are exercised by H2's
builds. No footprint guard (rule lemmas and one closed six-node term). The reds test the two NEW shapes; the transcribed forward
rules rest on the probe's red (bf-996) for the forward shape.
