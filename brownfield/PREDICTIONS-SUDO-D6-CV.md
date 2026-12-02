# PREDICTIONS — STATUS-vir row 586, stage 0b: D6's green port onto its `--cap-var` term, closed by its two caps

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`. It is pinned BEFORE any of the three Lean files below
exists in the tree and before any build for them. Stage 0a (RESULTS-SUDO-D6-CV0) produced the term (TL_unesc_packed_fixed_mcv.lean)
and its probe (UnescD6CvProbe.lean, which defines `eUv`). This is row 585 stage 0b's move (RESULTS-STRLCPY-CV), applied to D6's
three files: safety (row 548 SD1) and the value (DV1, DV2).

## The object
- **The generator, generalized (committed with this pin).**
  - Row 585's tools/mk_strlcpy_cv.py is split into an engine, tools/cv_port.py, and a config wrapper per program.
  - The move kept strlcpy's behaviour. Its wrapper's new `--check` mode regenerates the four GreenStrlcpyCv files in memory and
    compares them with the committed ones: **4 of 4 IDENTICAL**, rc 0 (7,286 / 4,916 / 5,752 / 5,576 B).
  - The check can fail. A mutant config with goR's target changed reads DIFFERS on exactly Cv2 and CvV2 (+2 B, +1 B: goR's three
    uses), 2 of 4 identical, rc 1.
  - The engine handles two source shapes that strlcpy's files did not have, and neither occurs in strlcpy's sources:
    - an `open` line wrapped onto an indented continuation (GreenUnescD6V1:15–16), kept whole;
    - a `/-!` module-doc header, carried iff the next non-blank item is carried.
- **tools/mk_unesc_d6_cv.py** writes GreenUnescD6Cv, GreenUnescD6CvV1 and GreenUnescD6CvV2 (namespace `Brownfield.UV`, beside the
  probe's `eUv`). It reads them from GreenUnescD6, GreenUnescD6V1 and GreenUnescD6V2 (namespace `Brownfield.SD`, over
  TL_unesc_packed_fixed_mc, row 548). Nothing is typed into a proof:
  - an item is CARRIED iff its code names T's term or a carried item (a fixpoint over the three files);
  - every other declaration is the source's own, opened from `Brownfield.SD` by name;
  - carried text gets exactly 16 named renames (tl_unesc_packed_fixed_mc_body→…_mcv_body, DlD→DlUv, FatD→FatUv,
    FatD_subst→FatUv_subst, sd_chain→uv_chain, sd_default→uv_default, TD→TUv, goD→goUv, goRD→goRUv, jD→jUv, eUnescPacked→eUv',
    eUnescPacked_eq→eUv'_eq, unesc_packed_safe→unesc_packed_cv_safe, TVd→TVdv, H11d→H11dv, unesc_packed_value→unesc_packed_cv_value);
  - 22 carried block lemmas keep their names (d0–d18 and their V variants, nullV);
  - the two entry items are REPLACED. The closed instance is
    `eUv' ua size fr k := ((eUv size k).subst 0 (.const (.cap fr) : Atom₂)).subst 0 (.const (.cap ua) : Atom₂)`, its order read
    from the term's header Γ₀ = [CAP_from, CAP_user_args]. `eUv'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout,
    taken whole.
- **The claims:**
  - `Brownfield.UV.unesc_packed_cv_safe` is row 548's `unesc_packed_safe` statement with `eUnescPacked ua size fr k` read as
    `eUv' ua size fr k`;
  - `Brownfield.UV.unesc_packed_cv_value` is row 548's `unesc_packed_value`, read the same way.

## Measured before this pin (the generator and the splice; no Lean; outputs dumped to scratch only)
- **Dry run:**
  - 3 files of 228, 161 and 171 lines (560 in all);
  - 38 items carried (23/5/10: 37 named and one `example`);
  - 10 declarations not carried (4/1/5), opened by name (4/2/6 names per file: Args args_mono dRet sD · NoZr sD ·
    Seg dRet hOfP joinS put_last vOfP);
  - D6V2's two `/-!` headers are dropped, because each heads only dropped items;
  - every rename fired: tl_unesc_packed_fixed_mc_body 7, DlD 2, FatD 14, FatD_subst 47, sd_chain 3, sd_default 2, TD 28, goD 39,
    goRD 4, jD 41, eUnescPacked 2, eUnescPacked_eq 2, unesc_packed_safe 1, TVd 35, H11d 7, unesc_packed_value 1;
  - `#print axioms` lines: 3/2/2 (Cv gains one for `eUv'_eq`).
- **The generator's refusals on D6's config, red first** (mutant config copies through `build()`, nothing written):
  - M1 drops the eUnescPacked_eq rename: rc 2, "old name eUnescPacked_eq survives";
  - M2 drops goRD's rename: rc 2, "carried goRD has no rename and is not in KEEP";
  - M3 adds a third cap to the Γ₀ map: rc 2;
  - M4 drops d3V from KEEP: rc 2;
  - the unmutated config: rc 0.
- **The spliced entry** equals GreenUnescD6's `eUnescPacked_eq` right-hand side after ONE normalisation, FatD→FatUv (`diff` empty).
  The state's cap slots read `(.const (.cap ua)) (.pair (.const (.cap fr))`, which is `sD`'s order (u then f).

## Predictions
| id | prediction | how it is read |
|---|---|---|
| DC1 | **The dispatcher keeps its shape.** `uv_chain` and the `example` (18 tested blocks) close by `rfl`. So does `uv_default`, against SD's own `dRet`: block 18 holds no memory op, so `--cap-var` inserts nothing there. | the build; the three items carry the source's text |
| DC2 | **The closed instance folds.** `eUv'_eq` closes by `rfl` on `[propext]` at most (eSv'_eq and eCv'_eq: `[propext]`). | the build; `#print axioms` |
| DC3 | **GREEN with the SAME tactic text.** One build of target `Brownfield.GreenUnescD6CvV2` builds all three files: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `unesc_packed_cv_safe`, `unesc_packed_cv_value` and every printed block lemma are within `[propext, Classical.choice, Quot.sound]`. **0 library lines, 0 new stepper rules, 0 edits** to the three sources, TL_unesc_packed_fixed_mc(v) and the steppers. Outside tools/, the stage only ADDS files. vstepV's `letRet_rule` takes each of the 23 inserted letE. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR b1a676d..HEAD` lists only tools/mk_strlcpy_cv.py |
| DC4 | **Budget.** ≤ 2 builds to green (≤ 4 counting my own reds), each `ticket P2` on committed sources. **0 hand edits to a generated file**: a defect is fixed in the generator, and the files are regenerated. Each port module builds within 6× its source module's time (sources: 3.0 s, 7.5 s, 5.4 s at bf-167/171/174; strlcpy's largest ratio was 4.6×). | the logs; `git log` on the three files |
| DC5 | **MA, the order is seen** (attempts/UnescD6CvMutA.lean = GreenUnescD6Cv.lean with eUv''s definition substituting ua at Γ₀ index 0 and fr at index 1; one line, audit mode): **RED, TWO errors, both on `eUv'_eq`**. One is the declaration-level "Not a definitional equality", the other the `rfl` term's mismatch (row 585's rule: a failed `theorem … := rfl` counts two). There are 0 errors in unesc_packed_cv_safe, which elaborates against eUv'_eq's stated type. | the log's error lines |
| DC6 | **MB, the binding is load-bearing** (MA plus the spliced right-hand side's two cap slots swapped to agree; two lines): **eUv'_eq is green**, and there is **ONE error, inside unesc_packed_cv_safe, at the second `rfl` of `exact jUv (d0 …) rfl rfl`** (jD's `ha'`). The entry's state then carries the caps in the other order from `sD … ua fr`. d0–d18, which are generic in their caps, have 0 errors. | the log's error lines |

## Not in this stage
Stages 1–4 and the x86 composition (row 585's template: TYPED by TypedS, STATICS, SRC by SrcRS, X86) follow, each pinned first.

## What would show this file wrong
- a library, source or stepper edit;
- an axiom beyond the three;
- a hand edit to a generated file;
- a red whose site is not the one pinned;
- strlcpy's `--check` reading anything but 4 of 4 after the move;
- this file edited after any of the three Lean files exists.
