# RESULTS — STATUS-vir row 585, stage 0b: strlcpy's green port onto its `--cap-var` term (PREDICTIONS-STRLCPY-CV, pinned a3da636)

Scored by the 130th vir head on local branch `brownfield-layer`. The order:
1. the pin and the generator (a3da636);
2. the four generated files, unedited, committed before any build (9a255a9);
3. bf-256 green (ca64ed2, with the two mutants, committed before they ran);
4. the reds bf-257 and bf-258 (2ed2c77).

**`Brownfield.SV.strlcpy_cv_safe` and `Brownfield.SV.strlcpy_cv_value` are GREEN** at the first build (bf-256: `saltbuild EXIT=0`,
0 errors in both orders, no `sorry`; target `Brownfield.GreenStrlcpyCvV2`, all four files built: 11 s, 5.1 s, 5.6 s, 4.0 s).
- They are rows 537's `strlcpy_safe` and 540's `strlcpy_value`, word for word, with `eStrlcpy d s dsize` read as
  `eSv' d s dsize := ((eSv dsize).subst 0 (.const (.cap s))).subst 0 (.const (.cap d))`. That is T's `--cap-var` term, closed by
  src's cap at Γ₀ index 0 and dst's at index 1.
- Both are on `[propext, Classical.choice, Quot.sound]`, and so is every printed block lemma.
- This is the first cap-var port with STORES: 5 stores, 8 loads, 13 inserted `letE (ret <projection>)`.

## Scored
| id | measured | verdict |
|---|---|---|
| SC1 | `sv_chain`, the length `example` (15) and `sv_default` (against SL's own `slRet`) close by `rfl` in bf-256. | **HOLDS** |
| SC2 | `eSv'_eq` holds by `rfl` on **[propext]** (bf-256). `maxRecDepth 200000` was carried from crc32's eCv'_eq, as there, and is unmeasured. | **HOLDS** |
| SC3 | GREEN, as above. **0 library lines, 0 new stepper rules, 0 edits**: `git diff --name-only --diff-filter=MDR af277b3..HEAD` lists 0 files, so the stage only ADDS files. The renamed-source `diff` per file shows four things. (1) The header (4–5 lines), the imports (2) and one `open Brownfield.SL (…)` line. (2) The 26 dropped declarations (10/4/6/6), in deletion hunks: Cv1 four, Cv2 two, CvV1 two, CvV2 one. (3) Cv1's entry pair (eStrlcpy, eStrlcpy_eq → eSv', eSv'_eq). (4) The `#print` lines. **No carried line differs**, so every block lemma's tactic text is the source's after the 17 renames. vstepV's `letRet_rule` took each inserted letE; no rule was added and no goal was left open. | **HOLDS** |
| SC4 | **1 build to green** (≤ 2), `ticket P2`, on committed sources. **0 hand edits** to a generated file: the generator ran once, with `x` mode, and `--force` was never used. | **HOLDS** |
| SC5 | MA (one line, :104), bf-257 `saltbuild EXIT=1`. **TWO errors, both on `eSv'_eq`:** :107:0 "Not a definitional equality: the left-hand side eSv' d s dsize is not definitionally equal to the right-hand side …" (the declaration-level check that Lean runs on a theorem proved by `rfl`); :110:385 "Type mismatch rfl …" (the term itself). 0 errors in strlcpy_of_b8, which elaborated against eSv'_eq's stated type. | **site HOLDS; count FALSE** (2, pinned 1) |
| SC6 | MB (two lines, :104 and :110), bf-258 `saltbuild EXIT=1`. **ONE error, at :124:61**, inside strlcpy_of_b8 (span :112–:124): the second `rfl` of `exact jSv (s0 …) rfl rfl`. Its expected type shows the entry's state evaluating with `.cap s` in the slot where `sS … d s` puts d. eSv'_eq is green. s2 and s0 have 0 errors. | **HOLDS** |

## What happened
- **The generator, not a hand port.** tools/mk_strlcpy_cv.py derives the carried set by a fixpoint from T's term. It renames by a
  named list and splices the entry from splice_entry_cv.py. It refuses a surviving old name, an unrenamed carried name, a lossy split
  and a Γ₀ that is not the map's (three mutants, rc 2). Its dry run caught one gap before anything was written: `rw [eStrlcpy_eq]`
  inside two carried claims. That added the 17th rename and the survival check.
- **SC5's count was knowable from my own record.** bf-200 (crc32's first cap-var build) shows the same pair for a failed
  `:= rfl` theorem: "eCv'_eq's two rfl errors (:118, :119)" (RESULTS-CRC32-CV). I pinned 1 without reading it.
  - The rule going forward: a failed `theorem … := rfl` counts TWO errors in this toolchain, one at the declaration and one at
    the term.
- **MB measures the binding, not only the order.** With both sides swapped to agree, the closed instance still folds. The claim fails
  exactly where the precondition's regions meet the state's caps: the entry hand-off to s0. The block lemmas are generic in their
  caps, as predicted.

## Limits
- The statements are over the CLOSED instance. The open term's typing (⊢₂ / TypingB) is stage 1, PREDICTIONS-STRLCPY-TYPED
  (67ab1a0). The x86 edge is stages 2–4 plus the composition.
- "Each inserted letE was taken by letRet_rule" is read from the green: vstepV has no other letE rule, and no goal was left open.
  Which of the 13 lie on each proved path was not counted.
- `maxRecDepth 200000` on eSv'_eq is carried, not measured.
