# PREDICTIONS — STATUS-vir row 593, stage 0a: sum_copy's frame-cap term, probed

Pinned 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, BEFORE any build of the files below. T's
`--frame-cap` is scored (RESULTS-T-FRAMECAP, 5ef8863). Template: RESULTS-ADLER-CV0 and RESULTS-STRLCPY-CV0 (one build each).

## The object (committed with this pin)
- **Brownfield/TL_sum_copy_fcv.lean** (committed at 5ef8863): T `object/sum_copy.O0.ll --layer --no-default --cap-var
  --frame-cap --name tl_sum_copy_fcv`. Γ₀ = [CAP_buf, CAP_src]. `.alloc` 0, `.free` 0, `.load` 2, `.store` 1.
- **Brownfield/SumCopyFcvProbe.lean** (namespace `Brownfield.SF`):
  - `eSf n := raiseT (tl_sum_copy_fcv n)`;
  - `wf_sf` (`Tm.wfB 2`), `fn_sf` (`Tm.fnOk`) and `ok2_sf` (`Tm.ok2`), each at n = 5;
  - two controls, `wf_sf_short` (`Tm.wfB 1 … = false`) and `ok2_alloc` (`Tm.ok2 (raiseT (tl_sum_copy 0 5)) = false`).
  - Each is `decide +kernel`, as AdlerCvProbe's are.

## Predictions
| id | prediction |
|---|---|
| FV1 | **One build, `saltbuild EXIT=0`** (target Brownfield.SumCopyFcvProbe, `ticket P2`), 0 errors in both orders, no `sorry`. TL_sum_copy_fcv elaborates. |
| FV2 | `wf_sf`, `fn_sf` and `ok2_sf` are green, each on **[propext] or no axioms** (AdlerCvProbe's were [propext]). |
| FV3 | **Both controls are green:** `wf_sf_short` (one cap short) and `ok2_alloc`. The alloc term fails `Tm.ok2` at its `alloc`, as Fragment2.lean:32 says, so the frame step is what makes the term an S2 term. |
| FV4 | **Edits:** after this pin, 0 existing files change (`git diff --name-only --diff-filter=MDR <pin>..HEAD`). |

## What would show this file wrong
- `ok2_sf` false: some other construct of the frame term is outside S2-A;
- `ok2_alloc` TRUE: `Tm.ok2` does not reach the dispatcher's body, so the probe tests nothing about the alloc;
- a build red I did not pin.
