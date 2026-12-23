# PREDICTIONS — STATUS-vir row 722, stage 4: cares_size_fixed's value through the x86 edge (X86Zv), by G

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`, BEFORE X86Zv exists in the tree and before any build
for it. Stages 0b–3 are green (RESULTS-CARES-SIZE-CV, -TYPED, -STATICS, -SRC). The templates: p1's stage 4 (row 705, X86Up:
`up_noFaultPV` from a VALUE triple, `#stmt_id` IDENTICAL with the allowance once) and adler's (row 588, X86Av: ONE cap,
`envRel_cap1`, a `bits 64` value, and the red that deletes the value rewrite).

## The object
- **`Brownfield/S2B/X86Zv.lean`** (`Brownfield.S2BX`, 87 lines), **drafted by hand in scratch** from the two templates and copied
  in cmp-equal after this pin:
  - **`zv_noFaultPV`**: p1's `up_noFaultPV` proof text with the triple changed to stage 0b's cap-var VALUE triple
    (`ZV.cares_size_cv_value`) and its hypotheses to the value's (hz0, hzL, hzero, hnz, hz63). cares_size_fixed has no separate
    safety triple; the value triple's first conjunct is the no-fault half.
  - **`cares_size_x86_value`**: adler_x86's statement and proof at cares_size_fixed's instance: Γz, eTyZ, zvTr, ONE cap
    (`envRel_cap1 hnR`), the value `valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))))`, and **NO range hypotheses** (adler's
    `inRange adler`, `inRange len`: the term has no parameters, so `zv_ok2` takes none). Its proof: ONE application of
    `S3.B.G.compile_x86_noovf` (stages 1–3's typing, statics, `loader_ok`, `zv_noFaultPV`, `zv_srcInRange_typed` with Ln ≤ 2⁶⁰ from
    `Placed`), then ONE rewrite by stage 2's `zv_value_typed`.
  - `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_size_x86_value`.
- **`attempts/X86ZvMutV.lean`** (ZX5, by tools/mk_cares_size_x86_red.py): X86Zv with the value rewrite (line 80) deleted.

## Measured before this pin (no Lean)
- **Proof bodies, by script** (a scratch comparator under a named map): up_noFaultPV / zv_noFaultPV 15 of 15 lines and
  adler_x86 / cares_size_x86_value 9 of 9, **both EQUAL**; every argument rewrite in the map fired.
- `zv_noFaultPV` and `cares_size_x86_value` occur nowhere in Brownfield/.
- `#stmt_id` compares the five closing binders and the BODY only (StmtId.lean's header), with ONE allowance (`valOf X` → `valOf w`).
- The red's site, derived from the draft: deleting line 80 moves the final `exact ⟨mm, h⟩` to :80; its `h` is at column 13.

## The claim
Every terminating source run of cares_size_fixed's typed instance is matched, at some x86 step count, by an x86 state R3-related
to a word run that ends `done` with words VRel-related at `bits 64` to strlen(name) + 2 (`ofInt 64 (z + 2)`), or by a resource
exit: when name's first zero byte is at z inside its region (z < 2^63), with G's x86-layout parameters.

## Predictions
| id | prediction |
|---|---|
| ZX1 | `zv_noFaultPV` is GREEN on the three axioms with up_noFaultPV's proof text after the map. |
| ZX2 | **`cares_size_x86_value` is PROVED** on the three axioms with **no new S3, chain or composition lemma**: one application of G and one rewrite by `zv_value_typed`. Its hypotheses about the program are cares_size_cv_value's (hz0, hzL, hzero, hnz, hz63) and name's region; NO range hypothesis. |
| ZX3 | `#stmt_id` logs **IDENTICAL, the allowance fired 1 time** (the value for the run's `valOf w`). |
| ZX4 | **Budget:** ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red). 0 edits to existing files: `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. |
| ZX5 | **The red** (attempts/X86ZvMutV.lean, audit mode): **ONE error, at :80:13**, the `h` of the final `exact ⟨mm, h⟩` (h relates `valOf w`, not strlen + 2). 0 errors in zv_noFaultPV. So the value rewrite is load-bearing: G alone does not say WHAT is returned. |

Builds: `PRIO=P2 ./logged-build.sh bf-420 Brownfield.S2B.X86Zv`, then `PRIO=P2 ./logged-build.sh bf-421 attempts/X86ZvMutV.lean`.

## Not in this stage
cares_count (stages 0a–4), then cares_encode_fixed with a re-price gate after its stage 3 (PRICE-CARES-ITEM5-X86's order).

## What would show this file wrong
- a premise of G that cares_size_fixed cannot supply from stages 1–3 and the value triple;
- a hypothesis beyond ZX2's; an axiom beyond the three; `#stmt_id` reading anything but IDENTICAL with one allowance;
- a red whose site is not :80:13; this file edited after X86Zv exists in the tree.
