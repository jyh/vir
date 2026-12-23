# PREDICTIONS — STATUS-vir row 595, stage 2: sum_copy's static premises, its value carried onto the typed instance, and env (strlcpy's row 585 stage 2)

Written 2026-12-02 by the 134th vir head on local branch `brownfield-layer`, after stage 0b was scored (RESULTS-SUMCOPY-CV, a3edbe9)
and before any build for this stage. **The order, exactly:**
- The 133rd head DRAFTED the three Lean files in the working tree, uncommitted and unbuilt, while stage 0b was red.
- I read them whole before writing this file. So these predictions are written with the drafts in view, as strlcpy's were.
- This pin is committed first. The drafts and the red's writer follow in a separate commit, and the build comes after both.
- No draft is edited between this pin and the first build.

## The object (three files: strlcpy's StaticsSv, EnvSv and TransferSv re-aimed; hand-written, no spliced term)
- **Brownfield/S2B/StaticsSf.lean** (63 lines, namespace `Brownfield.S2BS`) is for `eTyF n` (stage 1). Γ₀ = `Γf` = [tcap, tcap],
  with values [cap pb, cap p], the frame first.
  - `sfBody` is the typed term under its ONE `ofInt .w32` bind.
  - `sf_ok2`: `Tm.ok2 (eTyF n) = true` when `inRange n`, by one `show` and `rfl`. Its control `ctlF_ok2_big` (n = 2^63) is `false`.
  - `sf_hT`; `sf_good` and `sf_hlen` (Γ₀'s order).
  - `sf_link`: `raiseT (lowerT (instL 0 [cap pb, cap p] (eTyF n))) = SF.eSf' pb p n` by `rfl`.
- **Brownfield/S2B/TransferSf.lean** (52 lines):
  - `sf_lowerT_link`, `sf_frag_typed` and `sf_frag_eSf'` (by `rfl`);
  - `sf_value_typed`: every ⟶₂ run of the typed instance that returns, returns `b32 (sumTo f p (min n 16))` read through `valOf`.
    It leaves src unchanged and the frame holding some bytes (greenF's PostF), for every frame contents g it started with.
- **Brownfield/S2B/EnvSf.lean** (32 lines, namespace `Brownfield.S2BE`):
  - `sf_compile_noovf`, which is `VIRC.B.compile_refines_noovf` applied to stages 1–2's premises;
  - `envRel_cap2 hb hs`, `loader_ok`, and `hsrc` open.

## Predictions
| id | prediction |
|---|---|
| SF1 | `sf_ok2` is green with `show ((inRange n && true) && Tm.ok2 sfBody) = true`, one bind's shape (`Atom.ok2` of an int const is the width-free 64-bit `inRange`, so the `.w32` bind changes nothing). `ctlF_ok2_big` is `false` by `rfl`. |
| SF2 | `sf_hT`, `sf_good`, `sf_hlen` and `sf_link` are green on [propext] or none. **`sf_link` holds by `rfl` with Γ₀'s order [cap pb, cap p]**, which is the order of `eSf'`'s two substitutions (GreenSumCopyFcv.lean:203, pb first). |
| SF3 | `sf_value_typed` is green on the three axioms, from `SF.greenF` with no new ⟶₂ lemma. Its proof is TransferSv's text with sum_copy's names. Its hypotheses are greenF's four (`hn1`, `hn2`, `hL`, `hf`) plus the frame (σ, σf, hP, hd, hwf). **No hypothesis names g's contents.** |
| SF4 | `sf_compile_noovf` is green on the three axioms. `envRel_cap2 hb hs` is UNCHANGED (generic), and the compiled run starts from `[scaleLay pb, 16, scaleLay p, L]`. **The frame enters exactly as src does: one region lookup, `σ.R.lookup pb = some 16`.** There is no premise about its contents and no premise specific to a store. |
| SF5 | **Budget:** ≤ 70 + ≤ 60 + ≤ 40 lines (the drafts measure 63, 52 and 32 at this pin; no fix may cross a bound). ≤ 3 builds at `ticket P2` on committed sources: ONE build of `Brownfield.S2B.EnvSf` and `Brownfield.S2B.TransferSf` together, plus the red (SF6). `maxRecDepth 200000` is carried on each `rfl` over the term. |
| SF6 | **A pinned red** (attempts/StaticsSfMutL.lean, written by tools/mk_sumcopy_statics_red.py, audit mode). It changes one line: `sf_link` with the cap list reversed, `[cap p, cap pb]`. Predicted: **TWO errors, both on `sf_link`**: the rfl-theorem check at the `set_option … in` that heads the declaration, and the term. 0 errors elsewhere. This is the count recorded at RESULTS-STRLCPY-STATICS SS5. |

**What would show this file wrong:**
- a static premise that fails for sum_copy's frame term but held for strlcpy;
- a premise about the frame's contents;
- a new ⟶₂ lemma;
- any axiom beyond the three;
- a draft or a row edited after this pin, except by a dated addendum.
