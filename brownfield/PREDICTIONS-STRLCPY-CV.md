# PREDICTIONS — STATUS-vir row 585, stage 0b: strlcpy's green port onto its `--cap-var` term, closed by its two caps

Pinned 2026-12-02 by the 130th vir head on local branch `brownfield-layer`, BEFORE any of the four Lean files below exists in the
tree and before any build for them. Stage 0a (RESULTS-STRLCPY-CV0) produced the term (TL_strlcpy_mcv.lean) and its probe
(StrlcpyCvProbe.lean, which defines `eSv`). This is crc32's row 565/567 move (RESULTS-CRC32-CV, RESULTS-CRC32-CV-VALUE) applied to
strlcpy's four files, and the first one with stores.

## The object
- **tools/mk_strlcpy_cv.py** (committed with this pin) writes GreenStrlcpyCv1, GreenStrlcpyCv2, GreenStrlcpyCvV1 and
  GreenStrlcpyCvV2 (namespace `Brownfield.SV`, beside the probe's `eSv`). It reads them from GreenStrlcpy1, GreenStrlcpy2,
  GreenStrlcpyV1 and GreenStrlcpyV2 (namespace `Brownfield.SL`, over TL_strlcpy_mc, rows 537 and 540). Nothing is typed into a proof:
  - an item is CARRIED iff its code names T's term or a carried item (a fixpoint over the four files);
  - every other declaration is the source's own, opened from `Brownfield.SL` by name;
  - carried text gets exactly 17 named renames (FatS→FatSv, TS→TSv, goS→goSv, jS→jSv, goR→goRSv, TV→TVv, H8T→H8Tv,
    H8V→H8Vv, DlS→DlSv, FatS_subst→FatSv_subst, sl_chain→sv_chain, sl_default→sv_default, tl_strlcpy_mc_body→tl_strlcpy_mcv_body,
    eStrlcpy→eSv', eStrlcpy_eq→eSv'_eq, strlcpy_safe→strlcpy_cv_safe, strlcpy_value→strlcpy_cv_value);
  - the two entry items are REPLACED. The closed instance is
    `eSv' d s dsize := ((eSv dsize).subst 0 (.const (.cap s) : Atom₂)).subst 0 (.const (.cap d) : Atom₂)`, its order read from the
    term's header Γ₀ = [CAP_src, CAP_dst]. `eSv'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout, taken whole.
- **The claims:**
  - `Brownfield.SV.strlcpy_cv_safe` is row 537's `strlcpy_safe` statement with `eStrlcpy d s dsize` read as `eSv' d s dsize`;
  - `Brownfield.SV.strlcpy_cv_value` is row 540's `strlcpy_value`, read the same way.

## Measured before this pin (the generator and the splice; no Lean)
- **Dry run:**
  - 4 files of 130, 93, 105 and 104 lines (432 in all);
  - 29 items carried (15/5/5/4: 28 named and one `example`);
  - 26 declarations not carried (10/4/6/6), opened by name (9/9/13/15 names per file);
  - every rename fired: tl_strlcpy_mc_body 7, DlS 2, FatS 14, FatS_subst 49, sl_chain 3, sl_default 2, TS 12, H8T 7, goS 37, jS 23,
    goR 3, TV 12, H8V 7, eStrlcpy 4, eStrlcpy_eq 2, strlcpy_safe 1, strlcpy_value 1;
  - `#print axioms` lines: 3/3/2/3. V1's `cpyAt_succ` line is dropped (not carried), and Cv1 gains one line for `eSv'_eq`.
- **The generator's refusals, red first** (mutant copies in scratch, `--dry-run`):
  - M1 drops the eStrlcpy_eq rename: rc 2, "old name eStrlcpy_eq survives";
  - M2 drops goR's rename: rc 2, "carried goR has no rename and is not in KEEP";
  - M3 adds a third cap to the Γ₀ map: rc 2;
  - the unmutated copy: rc 0.
- **The spliced entry** (377 B) equals GreenStrlcpy1's `eStrlcpy_eq` right-hand side after three named normalisations: FatS→FatSv,
  `(bv 0)` unfolded, and the letOp list element parenthesised. Control: the same text with the two cap slots swapped DIFFERS.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SC1 | **The dispatcher keeps its shape.** `sv_chain` and the `example` (15 tested blocks) close by `rfl`. So does `sv_default`, against SL's own `slRet`: block 15 holds no memory op, so `--cap-var` inserts nothing there. | the build; the three items carry the source's text |
| SC2 | **The closed instance folds.** `eSv'_eq` closes by `rfl` on `[propext]` at most (crc32's eCv'_eq: `[propext]`). | the build; `#print axioms` |
| SC3 | **GREEN with the SAME tactic text.** One build of target `Brownfield.GreenStrlcpyCvV2` builds all four files, with `saltbuild EXIT=0`, 0 errors in both orders and no `sorry`. `strlcpy_cv_safe`, `strlcpy_cv_value` and every printed block lemma are within `[propext, Classical.choice, Quot.sound]`. **0 library lines, 0 new stepper rules, 0 edits** to the four sources, TL_strlcpy_mc(v) and StepperV. Each inserted `letE (ret <projection>)` before strlcpy's 8 loads and 5 stores is taken by `letRet_rule`, vstepV's first alternative. A renamed-source `diff` against each output differs only in: the header, the imports, the namespace and open lines, the 26 dropped declarations, the two replaced entry items and the `#print` lines. | EXIT; errors (both orders); axioms; `git diff --stat`; the per-file diff read |
| SC4 | **Budget:** ≤ 2 builds to green (≤ 4 counting reds of my own), each `ticket P2` on committed sources. **0 hand edits to a generated file**: a defect is fixed in the generator and the files are regenerated (`--force` overwrites only this tool's own output). | the logs; `git log` on the four files |
| SC5 | **MA, the order is seen** (attempts/StrlcpyCvMutA.lean = GreenStrlcpyCv1.lean with eSv''s definition substituting d at Γ₀ index 0 and s at index 1; one line, audit mode): **RED, ONE error, at `eSv'_eq`** (its `rfl`). strlcpy_of_b8 elaborates against eSv'_eq's stated type. | the log's error lines |
| SC6 | **MB, the binding is load-bearing** (MA plus the spliced right-hand side's two cap slots swapped to agree; two lines): **eSv'_eq is green**, and **every error is inside strlcpy_of_b8**, expected ONE, at the `jSv` hand-off's `rfl` (the entry's state carries the caps in the other order from `sS … d s`). There are 0 errors in s2 and s0, which are generic in their caps. | the log's error lines against each declaration's span |

## Not in this stage
Stages 1–4 and the x86 composition (crc32's rows 568–580 template, one predictions file per stage) follow, each with its own pin.

## What would show this file wrong
A library, source or stepper edit; an axiom beyond the three; a hand edit to a generated file; a red whose site is not the one
pinned; or this file edited after any of the four Lean files exists.
