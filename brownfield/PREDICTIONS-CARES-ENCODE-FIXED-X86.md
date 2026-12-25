# PREDICTIONS — STATUS-vir row 722 cares_encode_fixed stage 4: the writer's VALUE at x86 (G at its instance)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE X86Fv exists in the tree and before any build
for it, after the re-price gate (PRICE-CARES-ITEM5-X86 ADDENDUM 1, 9d966f1). Stages 0a–3 are scored (RESULTS-CARES-ENCODE-FIXED-
CV0, -CV, -TYPED, -STATICS, -SRC). The template is this row's cares_count stage 4 (X86Kv, 5/5), with row 705's two-cap shape
(X86Up).

## The object (written by tools/mk_cares_encode_fixed_x86.py from X86Kv, never retyped)
The header replaced whole; then 37 ordered COUNTED replacements (derive pass: 37 rows, 0 mismatches; one residue at the first run,
`cares_count` in this tool's OWN new docstrings naming the template, reworded before this pin; then none). The second cap: q0's
lookup `hqR`, q0's two loader words in `hD` and in the resource-exit disjunct, `[true, true]`, `fv_hlen`/`fv_good` at (name, q0),
`envRel_cap2 hnR hqR`; the instance list `[cap name, cap q0]` (3 sites). The value: stage 2's `fv_value_typed` (the z + 2 room,
the one row 709's `cares_versions` and item 5 compose), its hypotheses hz64 and hroom in place of hK, its post's value
`bv32 (retC (enc (bsR name fn z 0)))`. The no-fault half is the SAME value triple's safety half (X86Kv's and X86Up's shape).
**Bank 170 named the separate safety triple `cares_fixed_cv_safe` for it; that is the named fallback**, taken only by a dated
addendum if the value triple's half does not serve.
- **X86Fv** (92 lines): `fv_noFaultPV`, `cares_fixed_x86_value`; `#print axioms` for both; `#stmt_id` against G.
- **attempts/X86FvMutV.lean** (91 lines): X86Fv with the value rewrite's line (:85) deleted.

## Measured before this pin (no Lean)
- The dry run: X86Fv 92 lines, the red 91; the red's site from the tool: the final `exact ⟨mm, h⟩` moves to :85, its `h` at **:85:13**.
- The opened-name census (tools/open_census.py) on the dry X86Fv: 6 named opens (`NoZ bsR put bv32 enc retC`), **0 findings**.
- New names `cares_fixed_x86_value`, `fv_noFaultPV`, `X86FvMutV`: 0 files in the tree (`git grep -F -c`; the control
  `cares_count_x86_value` in 7); `X86Fv` only in the re-price addendum's prose.

## Predictions
| id | prediction |
|---|---|
| EX1 | `fv_noFaultPV` is GREEN on the three axioms with kv_noFaultPV's proof text after the tool's map. |
| EX2 | **`cares_fixed_x86_value` is PROVED** on the three axioms with **no new S3, chain or composition lemma**: one application of G and one rewrite by `fv_value_typed`. Its hypotheses about the program are cares_fixed_cv_value's (hz0, hzL, hzero, hnz, hz64, hroom), the two regions in hP, and the two lookups; NO range hypothesis, NO region bound beyond Placed's (name's, for stage 3), and NOTHING bounding q0's length beyond hroom. |
| EX3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time**, as X86Kv's. |
| EX4 | **Budget:** ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red). 0 edits to existing files: `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |
| EX5 | **The red** (attempts/X86FvMutV.lean, audit mode): **ONE error, at :85:13**, the `h` of the final `exact ⟨mm, h⟩`; 0 errors in fv_noFaultPV. The value rewrite is load-bearing. |

Builds: `./logged-build.sh bf-442 Brownfield.S2B.X86Fv`, then `./logged-build.sh bf-443 attempts/X86FvMutV.lean` (P2, O111).

## What would show this file wrong
- a premise of G that the writer cannot supply from stages 1–3 and the value triple (the fallback then by addendum);
- a hypothesis beyond EX2's; an axiom beyond the three; `#stmt_id` reading anything but IDENTICAL with one allowance;
- a red whose site is not :85:13; this file edited after X86Fv exists in the tree, except a dated addendum.
