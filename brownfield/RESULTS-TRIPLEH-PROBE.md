# RESULTS-TRIPLEH-PROBE — STATUS-vir row 862 H1, the probe: a TOTAL twin of `Triple` and three rules

Scored 2026-12-07 by the 221st vir head against PREDICTIONS-TRIPLEH-PROBE, pinned at local `brownfield-layer` 53edd922 before any
build. Two logs of record, bf-995 (green) and bf-996 (red), no probe and no repair. **5 HOLD, 1 PART FALSE (T3: the red's column).**

## Scores
| id | verdict | measured |
|---|---|---|
| T1 | HOLDS | bf-995 (target `Brownfield.TripleH`, ticket P1): `saltbuild EXIT=0`; errors 0 file-first, 0 error-first, plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.TripleH (3.9s)`; 01:51:15 to 01:51:20 PST by `date` around the call |
| T2 | HOLDS | 4 axiom lines naming `Brownfield.TH.` (TripleH.lean:85–88): halts_not_diverges, letE_ruleH, pure_step_ruleH, ld1H, each `[propext, Classical.choice, Quot.sound]`; 0 `sorryAx` in the log |
| T3 | PART FALSE | bf-996 (`attempts/TripleHRed.lean`, audit, ticket P1): `saltbuild EXIT=1`, no abort; exactly ONE error by the union of both orders (1 file-first, 0 error-first; plain `grep -c error` 1), on line 43 as predicted, but at column **9**, not 2: `attempts/TripleHRed.lean:43:9`. Lean places an `rcases` failure at the PATTERN `⟨h₁t, h₁h⟩`, not at the `obtain` keyword the prediction named |
| T4 | HOLDS | that error is "Tactic `rcases` failed: `h₁ : ∀ (σ σf : Store), P σ → … ∧ ∀ a σ', Steps₂ … → ∃ v σq, …` is not an inductive datatype" (the needle `not an inductive datatype` counts 1): the weakened premise is the partial triple, unfolded, with no halting component to take |
| T5 | HOLDS | TripleH.lean is 88 lines by `wc -l`; the green took 1 build of record (green first time); each halting half is a constructor its rule's premises already supply (`Step₂.pure hstep`, `Step₂.op hvs hop`, `Step.letRet hv`) under `Steps₂.step`, and for `letE` `Steps₂.letE` + `Steps₂.trans`; no other lemma was needed |
| T6 | HOLDS | `git diff --name-only --diff-filter=MDR 53edd922^..HEAD` lists 0 files; and with this file and the two logs staged, `git diff --cached --name-only --diff-filter=MDR 53edd922^` lists 0 (the scoring commit adds files only) |

Not predicted, recorded: in bf-996 the failed `letE_ruleH` prints `[propext, sorryAx, Classical.choice, Quot.sound]`; the other
three declarations print the green's set. (At bf-680 a failed theorem printed "does not depend on any axioms"; this one, a
tactic failure inside a theorem whose statement elaborated, lists `sorryAx`.)

## What the probe says about H1's price
- **The price's first "would show wrong" item did not fire on these three.** Each twin is its plain rule plus one forward
  run, and the forward step was already a premise. H1 whole is a transcription for every rule whose plain proof goes FORWARD
  (`letRet_rule`, `ite_true/false_rule`, `enter`, `enter_default`, `dispatch` are `pure_step_rule` instances; `mopR`, `ldL`,
  `stR`, `freeR` are `letOp_rule` instances over an op triple; `ite_both` and `ite_cases` split on a Bool).
- **ADDENDUM 1's no-fault route was not needed here.** The forecast in the predictions stands for H1 whole: `step_back`
  (Stepper.lean:29, under `jump_congr`) is the one rule whose halting half runs backward along a step, so its twin needs a
  determinism premise (`hdet`, as `pure_step_rule` takes). Scored at H1, not here.
- **Non-vacuity is a theorem:** `halts_not_diverges` proves TripleH excludes exactly the hang form `v1_diverges_D3` states, so
  H3's pair (v1.1.2 total at D3 beside v1.1.1's hang) is stated on one semantics with nothing between them.
- The figure is unchanged: H1 150–300 lines, 2–4 builds (the probe spent 1 green and 1 red of them).

## Limits
- Three rules of about twelve, plus helpers; no program term was stepped (no footprint guard was run; the module holds rule
  lemmas only).
- The red shows the green's proof USES h₁'s halting component where it says it does (the destructuring line); it does not by
  itself show that no other proof of the weakened statement exists. That claim is semantic and is what `halts_not_diverges`
  plus `v1_diverges_D3` carry: a partial triple holds on a hang, a total one cannot.
