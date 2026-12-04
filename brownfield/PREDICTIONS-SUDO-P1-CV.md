# PREDICTIONS — STATUS-vir row 705, stage 0b: p1's value port onto its `--cap-var` term, closed by its two caps

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`. It is pinned BEFORE the Lean file below exists in the
tree and before any build for it. Stage 0a (RESULTS-SUDO-P1-CV0) produced the term (TL_unesc_packed_mcv.lean) and its probe
(UnescD6P1CvProbe.lean, which defines `eUp`). This is row 586 stage 0b's move (PREDICTIONS-SUDO-D6-CV, RESULTS-SUDO-D6-CV),
applied to p1's one proof file: row 704's value off the bug (GreenUnescD6P1V, namespace `Brownfield.SP1`).

## The object
- **tools/mk_unesc_p1_cv.py** writes GreenUnescD6P1CvV (namespace `Brownfield.UP`, beside the probe's `eUp`) from GreenUnescD6P1V
  through tools/cv_port.py. Nothing is typed into a proof:
  - an item is CARRIED iff its code names T's term or a carried item (the fixpoint);
  - every other declaration is the source's own, opened from `Brownfield.SP1` by name;
  - carried text gets exactly 14 named renames (tl_unesc_packed_mc_body→…_mcv_body, DlP→DlUp, FatP→FatUp, FatP_subst→FatUp_subst,
    sp_chain→up_chain, sp_default→up_default, pRet→upRet, TVp→TVup, goP→goUp, goRP→goRUp, jP→jUp, eUnescPackedP1→eUp',
    eUnescPackedP1_eq→eUp'_eq, unesc_packed_p1_value→unesc_packed_p1_cv_value);
  - 7 carried block lemmas keep their names (d12V, d10V, d9V, d8V, d3V, d1V, d0V);
  - three entry items are REPLACED. The closed instance is
    `eUp' ua size fr k := ((eUp size k).subst 0 (.const (.cap fr) : Atom₂)).subst 0 (.const (.cap ua) : Atom₂)`, its order read
    from the term's header Γ₀ = [CAP_from, CAP_user_args]. `eUp'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout,
    taken whole. **p1's default holds memory ops** (block 12, for.end: `*--to = '\0'`), so `pRet` is replaced by `upRet`, the
    cap-var term's own default (tools/default_block_cv.py), by the engine's `default` key (row 600's, m2's case).
- **The engine gains one optional key, `exclude` (committed with this pin).** It names dependents of the term that the port does
  NOT carry. Each must be a dependent, and a carried item that names an excluded one is refused, so the set is closed upward.
  - p1's config excludes three: `unesc_item5` (it pairs p1 with p2's MOVECHK instance, SD's `eUnescPacked`; item 5 at x86 is this
    row's last stage, over both compiled runs) and `P1ValueNoBugClause` with `p1_value_needs_domain` (a refutation over the
    movechk term, RefuteUnescD6's `p1_refuted_V2`; it stays there).
  - **Without the key nothing changes:** `--check` on the four existing wrappers reads **15 of 15 IDENTICAL** after the change
    (strlcpy 4, D6 3, m2 3, adler 5), as it did before it.
- **The claim:** `Brownfield.UP.unesc_packed_p1_cv_value` is row 704's `unesc_packed_p1_value` statement with
  `eUnescPackedP1 ua size fr k` read as `eUp' ua size fr k`.

## Measured before this pin (the generator and the splice; no Lean; the output dumped to scratch only)
- **Dry run:** one file of 299 lines; 21 items carried (20 named and one `example`); 10 declarations not carried, 7 of them opened
  by name (NoBug hitsBug hitsBug_esc hitsBug_keep hitsBug_sp sP unesc_len_pos) and the 3 excluded. Every rename fired:
  tl_unesc_packed_mc_body 7, DlP 2, FatP 13, FatP_subst 17, sp_chain 3, sp_default 2, pRet 3, TVp 27, goP 14, goRP 2, jP 14,
  eUnescPackedP1 1, eUnescPackedP1_eq 1, unesc_packed_p1_value 1. `#print axioms` lines: 4 (eUp'_eq, d3V, d1V, the value). No
  `sorry`.
- **The generator's refusals on p1's config, red first** (mutant config copies through `build()`, nothing written):
  - X1 excludes `P1ValueNoBugClause` only: rc 2, "carried p1_value_needs_domain names excluded P1ValueNoBugClause";
  - X2 adds `hitsBug` to the excluded: rc 2, "exclude hitsBug is not a dependent of the term";
  - X3 drops the `exclude` key: rc 2, "carried P1ValueNoBugClause has no rename and is not in KEEP";
  - X4 drops the `default` key: rc 2, "pRet is renamed or kept but is not carried";
  - X5 excludes `unesc_item5` and `P1ValueNoBugClause` only: rc 2 (as X1);
  - X0, the unmutated config: rc 0.
- **The spliced entry** equals GreenUnescD6P1V's `eUnescPackedP1_eq` right-hand side after ONE normalisation, FatP→FatUp (423
  characters each, equal). The state's cap slots read `(.const (.cap ua)) (.pair (.const (.cap fr))`, which is `sP`'s order
  (u then f).
- **The default:** `pRet` has 3 `.letOp` and 0 `.letE`; `upRet` has the same 3 `.letOp` (1 `.load`, 2 `.store`) and **3 inserted
  `.letE`**, one per memory op.
- **Sites in the output** (line:column, columns from 0, read from the dry text; the written file must equal it, `--check`):
  `set_option maxRecDepth 200000 in` opens eUp'_eq's command at :275; its `rfl` is at :279:431; the value's
  `exact jUp (d0V size k hsz zs hk hne hseg hnb hSD _ _ _ _) rfl rfl` is at :292, its second `rfl` at :292:64.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| PV1 | **The dispatcher keeps its shape.** `up_chain` and the `example` (12 tested blocks) close by `rfl`. `up_default` closes by `rfl` against `upRet`, the cap-var term's own default. | the build |
| PV2 | **The closed instance folds.** `eUp'_eq` closes by `rfl` on `[propext]` at most (eUv'_eq: `[propext]`). | the build; `#print axioms` |
| PV3 | **GREEN with the SAME tactic text.** One build of target `Brownfield.GreenUnescD6P1CvV`: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `unesc_packed_p1_cv_value`, `d3V` and `d1V` are within `[propext, Classical.choice, Quot.sound]`. **0 library lines, 0 new stepper rules, 0 edits** to the source, TL_unesc_packed_mc(v) and the steppers. Outside tools/, the stage only ADDS files. vstepV's `letRet_rule` takes each inserted letE, upRet's three included (d12V's `vrunV`, the same text). | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR 17bc9e7..HEAD` lists only tools/cv_port.py |
| PV4 | **Budget.** ≤ 2 builds to green (≤ 4 counting my own reds), each `ticket P2` on committed sources. **0 hand edits to a generated file**: a defect is fixed in the generator and the file regenerated. The port module builds within 6× its source module's time (GreenUnescD6P1V: 6.2 s at bf-350, so ≤ 37 s). | the logs; `git log` on the file |
| PV5 | **MA, the order is seen** (attempts/UnescP1CvMutA.lean = GreenUnescD6P1CvV.lean with eUp''s definition substituting ua at Γ₀ index 0 and fr at index 1; one line, audit mode): **RED, TWO errors, both on `eUp'_eq`**: the declaration-level "Not a definitional equality" at :275:0 and the `rfl` term's mismatch at :279:431. There are 0 errors in unesc_packed_p1_cv_value, which elaborates against eUp'_eq's stated type. | the log's error lines |
| PV6 | **MB, the binding is load-bearing** (MA plus the spliced right-hand side's two cap slots swapped to agree; two lines): **eUp'_eq is green**, and there is **ONE error, at :292:64**, the second `rfl` of `exact jUp (d0V …) rfl rfl` (jP's `ha'`). The entry's state then carries the caps in the other order from `sP … ua fr`. The block lemmas, which are generic in their caps, have 0 errors. | the log's error lines |

Builds, in order, each on committed sources:
`PRIO=P2 ./logged-build.sh bf-401 Brownfield.GreenUnescD6P1CvV`, then `PRIO=P2 ./logged-build.sh bf-402 attempts/UnescP1CvMutA.lean`
and `PRIO=P2 ./logged-build.sh bf-403 attempts/UnescP1CvMutB.lean`.

## Not in this stage
Stages 1–4 (D6's template: TYPED, STATICS, SRC, X86) and the item-5 corollary at x86 follow, each pinned first.

## What would show this file wrong
- a library, source or stepper edit;
- an axiom beyond the three;
- a hand edit to the generated file;
- a red whose site is not the one pinned;
- any of the four existing wrappers' `--check` reading less than all identical after the engine change;
- this file edited after the Lean file exists.

## ADDENDUM 1 (2026-12-04, 168th head, written after the Lean file was committed and BEFORE bf-402 ran; the table above is not edited)
- **PV5's first site is mis-derived.** I pinned "Not a definitional equality" at :275:0, the `set_option maxRecDepth 200000 in`
  line, from RESULTS-SUDO-D6-CV DC5's parenthesis ("the declaration's command opens at :206 with `set_option … in`"). That
  parenthesis is false: in attempts/UnescD6CvMutA.lean the `set_option` line is :205 and :206 is the DOCSTRING. bf-277 shows the
  same rule (StaticsUvMutL: `set_option` :51, the error at :52, the docstring). So the measured rule is: the declaration-level
  error sits on the docstring's first line, after `set_option … in`.
- **Re-derived site: :276:0** (GreenUnescD6P1CvV's `set_option` is :275, its docstring opens at :276). The `rfl` term's site,
  :279:431, and PV6's :292:64 are unchanged.
- **How PV5 is scored:** against the table as pinned (:275:0), which this addendum predicts MISSES by one line, and separately
  against this addendum's :276:0. The error COUNT (two, both on eUp'_eq; 0 in the value theorem) is unchanged.
- The two copies of the false parenthesis (RESULTS-SUDO-D6-CV DC5, RESULTS-ADLER-CV AV6) are annotated in the same commit.
