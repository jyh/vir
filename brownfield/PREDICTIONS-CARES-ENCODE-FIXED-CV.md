# PREDICTIONS — STATUS-vir row 722 cares_encode_fixed stage 0b: the writer's safety and value ports onto its `--cap-var` term, closed by its two caps

Pinned 2026-12-04 by the 170th vir head on local branch `brownfield-layer`, BEFORE any of the Lean files below exists in the tree
and before any build for them. Stage 0a (RESULTS-CARES-ENCODE-FIXED-CV0, 4/4) produced the term (TL_cares_encode_fixed_mcv.lean:
33 blocks, NO parameters, Γ₀ = [CAP_name, CAP_q0]) and its probe (`eFv`). Templates: this row's cares_count stage 0b (one file,
no parameters) and row 705's p1 stage 0b (two caps, the reds).

## The object
- **tools/mk_cares_encode_fixed_cv.py** writes FOUR files (namespace `Brownfield.FV`, beside the probe's `eFv`) from row 709's four
  (namespace `Brownfield.CS`) through tools/cv_port.py: GreenCaresSafe → GreenCaresFixedCv (`cares_fixed_safe` →
  `cares_fixed_cv_safe`), GreenCaresV1 → GreenCaresFixedCvV1, GreenCaresV2 → GreenCaresFixedCvV2 (`cares_fixed_value` →
  `cares_fixed_cv_value`), GreenCaresVT → GreenCaresFixedCvVT (`cares_fixed_value_tight` → `cares_fixed_cv_value_tight`).
  16 named renames; 27 block lemmas keep their names; the closed instance
  `eFv' q0 name := ((eFv).subst 0 (.const (.cap name) : Atom₂)).subst 0 (.const (.cap q0) : Atom₂)` (Γ₀'s order READ from the
  term's header); `eFv'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout, taken whole. **The default is NOT replaced:**
  block 32 (`ret x.1`) has no memory op and is the same in the two terms, so `dRetC` is the source's own, opened by name.
- **ONE engine change (tools/cv_port.py), red first:** at HEAD the engine REFUSES this port (rc 2, `GreenCaresV2.lean: unknown
  top-level shape 'termination_by s.length'`: `encW` is a well-founded definition). The change: a column-0 `termination_by` or
  `decreasing_by` line continues the item above it (refused with no item above). **Regression:** every other wrapper's `--check`
  read 18 of 18 outputs IDENTICAL before the change and 18 of 18 after (adler 5, cares_count 1, cares_size 1, strlcpy 4, D6 3,
  m2 3, p1 1). `encW` does not name the term, so it is opened by name, never carried.
- **tools/mk_cares_encode_fixed_cv_reds.py** writes the two reds (FV5, FV6) from the first output.

## Measured before this pin (the generator, a scratch dump of its outputs, and two block maps; no Lean built)
- **Dry run (after the engine change):** four files of 298 / 213 / 282 / 351 lines; carried 25 / 3 / 10 / 5 items, opened 2 / 6 /
  11 / 12, dropped 3 / 5 / 9 / 0; `#print axioms` lines 3 / 2 / 2 / 2. Every rename fired: tl_cares_encode_fixed_mc_body 7, DlC 2,
  FatC 14, FatC_subst 97, cs_chain 3, cs_default 2, TC 34, goC 95, goRC 3, jC 74, eCaresFixed 3, eCaresFixed_eq 3,
  cares_fixed_safe 1, TCV 50, cares_fixed_value 1, cares_fixed_value_tight 1. No `sorry` in any output.
- **Blocks** (tools/block_map.py with and without `--cap-var`, compared per block by a scratch script): 11 SAME, the default
  included (blocks 3, 6, 7, 10, 14, 16, 17, 21, 28, 30, 32); 22 differ, each ONLY by one inserted `letE` per memory op (blocks 18
  and 31: 3 each; block 25: 4; 19 others: 1), 29 in all, as stage 0a counted.
- **Sites** (derived from the scratch dump of GreenCaresFixedCv): `set_option` :276, eFv'_eq's DOCSTRING :277, its `rfl` at
  **:280:376** (the line is ASCII); the claim's `exact jFv (d0 …) rfl rfl` at :292, its LAST `rfl` at **:292:67**.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| FV1 | `fv_chain` and the length `example` (32) close by `rfl`; `fv_default` closes by `rfl` against the source's `dRetC`. | the build |
| FV2 | `eFv'_eq` closes by `rfl` on `[propext]` at most. | the build; `#print axioms` |
| FV3 | **GREEN with the SAME tactic text:** one build of `Brownfield.GreenCaresFixedCvVT` (which builds all four), `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; `cares_fixed_cv_safe`, `cares_fixed_cv_value` and `cares_fixed_cv_value_tight` on the three axioms. 0 library lines, 0 new stepper rules, 0 edits to the sources, the TL files or the steppers; the engine's one change is the one above. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files |
| FV4 | **Budget.** ≤ 2 builds to green (≤ 4 with the two reds), `ticket P2`, committed sources; 0 hand edits to the generated files (`--check` 4 of 4 after the builds); each port builds within 6× its source's last logged build (Safe 5.7 s at bf-358, V1 3.6 s at bf-367, V2 2.4 s at bf-374, VT 3.8 s at bf-392). | the logs; `--check` |
| FV5 | **MA** (attempts/CaresFixedCvMutA.lean: the substitution order swapped, one line, :274): **TWO errors, both on eFv'_eq**, at **:277:0** and **:280:376**; 0 in cares_fixed_cv_safe. | the log |
| FV6 | **MB** (MA plus the spliced right-hand side's two cap slots swapped, lines :274 and :280): eFv'_eq green and **ONE error, at :292:67**, the last `rfl` of the claim's jump; 0 in the block lemmas. | the log |

Builds, in order, each on committed sources: `bf-433 Brownfield.GreenCaresFixedCvVT`, `bf-434 attempts/CaresFixedCvMutA.lean`,
`bf-435 attempts/CaresFixedCvMutB.lean`, each `PRIO=P2 ./logged-build.sh`.

## What would show this file wrong
- a library, source, stepper or engine edit beyond the one named; an axiom beyond the three; a hand edit to a generated file;
- a block the stepper cannot walk with its inserted letE; a red whose site is not the one pinned; this file edited after the Lean
  files exist, except a dated addendum.

## ADDENDUM 1 (2026-12-04 14:4x, the 170th head, after bf-433 and before any change): the first build is RED; one rename added
- **bf-433** (`Brownfield.GreenCaresFixedCvVT`): `saltbuild EXIT=1`, **10 errors, all in GreenCaresFixedCvV2**, at 5 sites (:108,
  :119, :184, :185, :194), each an `Ambiguous term encW` (`CS.encW : List ℕ → List ℕ × Bool` or `VIRC.encW : Const → W`) and the
  `simp`/type error it causes. GreenCaresFixedCv and -CvV1 built green (4.9 s, 3.9 s); `eFv'_eq` on [propext] and
  `cares_fixed_cv_safe` on the three axioms; -CvVT was not compiled (it imports -CvV2).
- **Cause:** the port opens `Brownfield.CS (… encW …)` by name, and `open VIRC` brings `VIRC.encW` (compiler/VIRC/Word.lean),
  which this port's import chain puts in scope through the probe. In the source, `encW` is in the CURRENT namespace (CS), which
  wins. **Census** (a scratch script over every name the four outputs open, against every declaration under compiler/, l1/, l2/,
  s3/): 35 opened names, **1 collides, `encW`**; the control (encW found) holds.
- **The fix (no engine, source or stepper edit):** a 17th rename in the wrapper, `encW → CS.encW` (qualified; it resolves to
  Brownfield.CS.encW from namespace Brownfield.FV). It can touch only files that use encW, so GreenCaresFixedCv and the two reds
  are unchanged; `--check` must read GreenCaresFixedCv and -CvV1 IDENTICAL and -CvV2 and -CvVT DIFFERS.
- **Predictions after the fix:** FV1, FV2, FV3 stand as written, judged at the next build. FV4's "≤ 2 builds to green" is now
  exactly one more build (bf-434); the reds move to bf-435 and bf-436 with the SAME pinned sites (FV5, FV6). This red is counted
  and disclosed in the RESULTS; it is not re-labelled a red of the plan.

## ADDENDUM 2 (2026-12-04 14:4x, the 170th head, before the regeneration): Addendum 1's fix as written was REFUSED; a second engine change
- The 17th rename was refused by the engine itself (`encW is renamed or kept but is not carried`): renames are for CARRIED names,
  and encW is opened. So Addendum 1's "no engine edit" is FALSE as written; it is struck by this addendum, not edited.
- **The second engine change (tools/cv_port.py):** an optional `cfg['qualify']` maps an OPENED source name to a qualified form
  written at its uses in carried text. Each must be a source name that is not carried, must fire, and must not survive unqualified.
  Without the key nothing changes. **Regression:** every other wrapper's `--check` 18 of 18 IDENTICAL after it. The wrapper carries
  `'qualify': {'encW': 'CS.encW'}` instead of the rename (fired 26 times).
- **Measured before the regeneration:** `--check` reads GreenCaresFixedCv and -CvV1 IDENTICAL, -CvV2 and -CvVT DIFFERS, as Addendum 1
  predicted; the open lists of -CvV2 and -CvVT each lose `encW` (opened 11 → 10, 12 → 11). FV3's "the engine's one change" is now
  TWO named changes (the WF clause, and `qualify`); everything else in FV1–FV6 and Addendum 1's build plan (bf-434 to green, reds
  at bf-435 and bf-436, the same sites) stands.
