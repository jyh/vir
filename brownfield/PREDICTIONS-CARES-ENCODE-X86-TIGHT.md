# PREDICTIONS — STATUS-vir row 722 cares_encode stage 4, the TIGHT variant: the 1.11.0 writer's value at x86 in a tight room

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE X86TightEv exists in the tree and before any
build for it, after X86Ev is scored (RESULTS-CARES-ENCODE-X86, 5/5).

## Why this file exists (the version corollary's first need)
Row 709's L2 `cares_versions` gives the 1.11.0 writer a region of length cntK, its own size function's VULNERABLE count, and
proves its value there with the TIGHT L2 value (`cares_p1_value_tight`, room |(enc s).1| ≤ cntK, from `cares_rel` off the bug).
cntK can be SHORTER than z + 2 (an escape is two source bytes for one output byte), so X86Ev's z + 2 room cannot serve the
corollary for this writer. The tight value is at L2 (stage 0b's `cares_p1_cv_value_tight`) and on the typed instance (stage 2's
`wv_value_typed_tight`); this stage carries it through G.

## The object (tools/mk_cares_encode_x86_tight.py from X86Ev, never retyped)
11 counted replacements (derive: 0 mismatches after one count was corrected from the measurement, 1 → 2, the docstring's bold
name): `hroom` → `hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq` (both theorems), the value triple →
`cares_p1_cv_value_tight` (for BOTH halves), the rewrite by `wv_value_typed_tight`, the names `wv_noFaultPVT` and
`cares_p1_x86_value_tight`. X86TightEv 91 lines; the red X86TightEvMutV (the rewrite's line :84 deleted) 90 lines, its `h` at
**:84:13**. The census: 0 findings. The three names: 0 files in the tree before this pin.

## Predictions
| id | prediction |
|---|---|
| WY1 | `wv_noFaultPVT` is GREEN on the three axioms from the TIGHT triple's safety half (X86Ev's proof text). |
| WY2 | **`cares_p1_x86_value_tight` is PROVED** on the three axioms: one application of G and one rewrite by `wv_value_typed_tight`; its hypotheses are WX2's with `hOutL` in place of `hroom`. |
| WY3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time**. |
| WY4 | ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red); `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |
| WY5 | **The red** (audit mode): **ONE error, at :84:13**; 0 errors in wv_noFaultPVT. |

Builds: `./logged-build.sh bf-453 Brownfield.S2B.X86TightEv`, then `./logged-build.sh bf-454 attempts/X86TightEvMutV.lean`.

## What would show this file wrong
- the tight triple's safety half failing where the z + 2 one served; a hypothesis beyond WY2's; an axiom beyond the three;
  `#stmt_id` other than IDENTICAL with one allowance; a red elsewhere than :84:13; this file edited after X86TightEv exists in the
  tree, except a dated addendum.
