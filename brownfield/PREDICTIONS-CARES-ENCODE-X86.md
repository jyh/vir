# PREDICTIONS — STATUS-vir row 722 cares_encode stage 4: the 1.11.0 writer's VALUE at x86 (G at its instance)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE X86Ev exists in the tree and before any build
for it, after stage 3 is scored (RESULTS-CARES-ENCODE-SRC). The template is the 1.12.0 writer's stage 4 (X86Fv, 5/5).

## The object (tools/mk_cares_encode_x86.py from X86Fv, never retyped)
The header replaced whole; then 29 counted replacements (derive: 0 mismatches after one typed count was corrected from the
measurement, 4 → 3): the EV/W names, `hz64` → `hlab : labsLt (2 ^ 31) (bsR name fn z 0)` (stage 2's value hypotheses), the
calls to `EV.cares_p1_cv_value` and `wv_value_typed`, `open Brownfield.CP (labsLt)`. The no-fault half is the value triple's
safety half, as X86Fv's. X86Ev 92 lines; the red X86EvMutV (the value rewrite's line :85 deleted) 91 lines, its `h` at **:85:13**.
The census on X86Ev: 0 findings. `cares_p1_x86_value`, `wv_noFaultPV`, `X86Ev`, `X86EvMutV`: 0 files in the tree before this pin.

## Predictions
| id | prediction |
|---|---|
| WX1 | `wv_noFaultPV` is GREEN on the three axioms with fv_noFaultPV's proof text after the tool's map. |
| WX2 | **`cares_p1_x86_value` is PROVED** on the three axioms with no new S3, chain or composition lemma: one application of G and one rewrite by `wv_value_typed`. Hypotheses: hz0, hzL, hzero, hnz, hlab, hroom, the two regions, the two lookups, and G's own; no range hypothesis; the only region bound is Placed's on name's region (for stage 3). |
| WX3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time**. |
| WX4 | **Budget:** ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red); `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |
| WX5 | **The red** (attempts/X86EvMutV.lean, audit mode): **ONE error, at :85:13**; 0 errors in wv_noFaultPV. |

Builds: `./logged-build.sh bf-451 Brownfield.S2B.X86Ev`, then `./logged-build.sh bf-452 attempts/X86EvMutV.lean` (P2, O111).

## What would show this file wrong
- a premise of G the writer cannot supply from stages 1–3 and the value triple; a hypothesis beyond WX2's; an axiom beyond the
  three; `#stmt_id` reading anything but IDENTICAL with one allowance; a red whose site is not :85:13; this file edited after
  X86Ev exists in the tree, except a dated addendum.
