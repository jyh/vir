# PREDICTIONS — STATUS-vir row 722 cares_count stage 4: cares_count's value through the x86 edge (X86Kv), by G

Pinned 2026-12-04 by the 170th vir head on local branch `brownfield-layer`, BEFORE X86Kv exists in the tree and before any build
for it. Stages 0a–3 are green (RESULTS-CARES-COUNT-CV0, -CV, -TYPED, -STATICS, -SRC). The template is this row's own stage 4 for the
size function (PREDICTIONS-CARES-SIZE-X86, X86Zv, 5 of 5 HOLD at its first build), whose own templates were p1's X86Up and adler's
X86Av.

## The object
- **`Brownfield/S2B/X86Kv.lean`** (`Brownfield.S2BX`), **written by `tools/mk_cares_count_x86.py`** from X86Zv: the header
  replaced whole, then 31 ordered replacements, each at a count DERIVED by the tool's `--derive` pass (0 mismatches, no residue
  of the size function's names), opened 'x'. X86Zv is not edited.
  - **`kv_noFaultPV`**: zv_noFaultPV's proof text with the triple changed to stage 0b's cap-var VALUE triple
    (`KV.cares_count_cv_value`) and its hypotheses to the value's (hz0, hzL, hzero, hnz, **hK : cntK name fn z < 2 ^ 31**).
  - **`cares_count_x86_value`**: cares_size_x86_value's statement and proof at cares_count's instance: Γk, eTyK, kvTr, ONE cap
    (`envRel_cap1 hnR`), the value `valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))))`, NO range hypotheses. Its
    proof: ONE application of `S3.B.G.compile_x86_noovf` (stages 1–3's typing and statics, `loader_ok`, `kv_noFaultPV`, and
    `kv_srcInRange_typed` with Ln ≤ 2⁶⁰ from `Placed`, as the size function's), then ONE rewrite by stage 2's `kv_value_typed`.
  - `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_count_x86_value`.
- **`attempts/X86KvMutV.lean`** (KX5, by the same tool): X86Kv with ONE line deleted, the value rewrite.

## Measured before this pin (no Lean built)
- The tool's dry run (scratch): X86Kv 88 lines, the red 87; the red deletes line :81, the final `exact ⟨mm, h⟩` is then at :81,
  its `h` at column 13 (from 0, in characters).
- `kv_noFaultPV` and `cares_count_x86_value` occur in 0 files under Brownfield/ and attempts/ (positive control: zv_noFaultPV in 1).
- **Bank 169's "extra region bound" is NOT needed:** stage 3 kept Ln ≤ 2⁶⁰ (RESULTS-CARES-COUNT-SRC), so the source-range premise
  is discharged from `Placed` exactly as the size function's.

## The claim
Every terminating source run of cares_count's typed instance is matched, at some x86 step count, by an x86 state R3-related to a
word run that ends `done` with words VRel-related at `bits 32` to cntK (the VULNERABLE count), or by a resource exit: when name's
first zero byte is at z inside its region (NoZ before it) and cntK < 2³¹, with G's x86-layout parameters.

## Predictions
| id | prediction |
|---|---|
| KX1 | `kv_noFaultPV` is GREEN on the three axioms with zv_noFaultPV's proof text after the tool's map. |
| KX2 | **`cares_count_x86_value` is PROVED** on the three axioms with **no new S3, chain or composition lemma**: one application of G and one rewrite by `kv_value_typed`. Its hypotheses about the program are cares_count_cv_value's (hz0, hzL, hzero, hnz, hK) and name's region; NO range hypothesis and NO region bound beyond Placed's. |
| KX3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time** (the value for the run's `valOf w`). |
| KX4 | **Budget:** ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red). 0 edits to existing files: `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |
| KX5 | **The red** (attempts/X86KvMutV.lean, audit mode): **ONE error, at :81:13**, the `h` of the final `exact ⟨mm, h⟩` (h relates `valOf w`, not cntK). 0 errors in kv_noFaultPV. So the value rewrite is load-bearing: G alone does not say WHAT is returned. |

Builds: `PRIO=P2 ./logged-build.sh bf-430 Brownfield.S2B.X86Kv`, then `PRIO=P2 ./logged-build.sh bf-431 attempts/X86KvMutV.lean`.

## Not in this stage
cares_encode_fixed (33 blocks) with a re-price gate after its stage 3 (PRICE-CARES-ITEM5-X86's order).

## What would show this file wrong
- a premise of G that cares_count cannot supply from stages 1–3 and the value triple;
- a hypothesis beyond KX2's; an axiom beyond the three; `#stmt_id` reading anything but IDENTICAL with one allowance;
- a red whose site is not :81:13; this file edited after X86Kv exists in the tree, except a dated addendum.
