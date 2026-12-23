# RESULTS-DN-X86-S3D — STATUS-vir row 850, stage S3d: musl's term at stage 3 from its top; `dn_compile` with hsrc discharged

Scored 2026-12-07 by the 217th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-X86-S3D (pin 8b892ce0, before
bf-972; no addendum). **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.**

## Verdict: 5 of 5 HOLD; row 850's stage 3 DONE
`Brownfield.S2BE.dn_compile` (S2B/SrcDnT.lean): S12's `dn_compile_noovf` with its open premise `hsrc` DISCHARGED. For every
en, src, space in range and every well-formed, placed store with cells in range whose regions dest and base have lengths Ldest and
Lbase, under DnClaim's three premises (B1 Lbase en src, SpaceOK Ldest space, MsgLen en) and ONE new premise, Lbase ≤ 2^60 [REDUNDANT given `hpl`: ADDENDUM 1], every
returning ⟶₂ run of musl v1.1.2 __dn_expand's typed instance is matched by a word run of its S1∘S2 compilation that ends `done`,
with a `VRel`-related result. No cell value is assumed. Through `dn_srcInRange_typed` (the transfer) and `dn_srcInRange` (the
top: the one `ofInt 32 space` letOp by `srcR_mop`, then one jump into S3b's `dn_srcR`, its twelve state arguments unified by
`rfl`).

| id | verdict | evidence |
|---|---|---|
| S3D-1 | **HOLDS** | A fresh regeneration into scratch after both builds: SrcDnT.lean and attempts/SrcDnTRed.lean (`--red`, which printed `RED-SITE 29:65` again), `cmp` 0 each. |
| S3D-2 | **HOLDS** | bf-972 (the red, built first) `attempts/SrcDnTRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders (`:L:C: error` 1, `^error:` 0), at **29:65**, "Application type mismatch" on the jump's second `rfl`: expected `Atom.eval (DNV.sDn 0 (BitVec.ofInt 32 space) (1#32) …) = some (… 0#Width.w32.n …)`, the named retval 1 against the term's 0. Nothing before it (the letOp step, `vnorm`) raised. |
| S3D-3 | **HOLDS** | bf-973 `Brownfield.S2B.SrcDnT`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings in SrcDnT.lean, built in 1.0 s. 3 axiom lines (SrcDnT.lean:68–70), each `[propext, Classical.choice, Quot.sound]`: `dn_srcInRange`, `dn_srcInRange_typed`, `dn_compile`. No import clash between S3b's stack and S12's. |
| S3D-4 | **HOLDS** | 2 logs: bf-972, bf-973. |
| S3D-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 8b892ce0^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 4 added files), measured before this file's commit. |

## Row 850, stage 3 whole (PRICE-MUSL-DN-X86 §3: 5–12 logs estimated)
The probe 1 log (bf-966, RESULTS-DN-X86-S3P), S3b 5 (bf-967..971), S3d 2 (bf-972, bf-973): **8 logs**, inside the estimate.
Three disclosed budgets, all S3b's (d3R and d22R at 400,000, d23R at 800,000, by the pinned rule).

## Limits
- Partial correctness of the compilation, at stage 3's range facts; the x86 headline (G and G_mem with dest's read-back) is
  X1/X2's (PRICE-MUSL-DN-X86 §3).
- `dn_compile`'s store hypotheses (`σ.WF`, `Placed σ`, `CellsInR σ`) are S12's loader's, unchanged; its three `inRange`
  premises are `dn_compile_noovf`'s, kept by the splice although B1, SpaceOK and MsgLen imply them.
- `Lbase ≤ 2^60` is a premise DnClaim does not carry (B1 bounds en BY Lbase, never Lbase itself); dest's bound comes from SpaceOK.
  **[SUPERSEDED by ADDENDUM 1: both bounds follow from `dn_compile`'s own `hpl : Placed σ`; the premise is redundant.]**
- No closed witness of `dn_compile`'s premises is built at this stage; the witness at D4 is the M C B R G step's.
- B1 is assumed (T's ONE-REGION rule); MsgLen is a hypothesis (row 846's limits).

## ADDENDUM 1 (2026-12-07, the 217th head, after 08dabed9; found reading W's X1 before row 851's pin; no Lean)
**The "one new premise" framing above is WRONG as a claim of need.** `dn_compile` also takes `hpl : Placed σ`, and `Placed`
(S2B/LoaderB.lean:19) is `∀ p n, σ.R.lookup p = some n → 0 ≤ p ∧ p + n ≤ 2 ^ 60`: with `hbase` it gives Lbase ≤ 2^60, and with
`hdest` it gives Ldest ≤ 2^60. So `hLbase` is REDUNDANT, and SpaceOK is used only for a bound `Placed` already gives. W's X1
derives each length bound exactly so (`have := hpl c L h; omega`, X86Uw.lean, green at bf-921); W's `uw_compile` carries the
same redundancy in its four bounds. The premises `dn_compile` NEEDS beyond the store's own facts are 0 ≤ src ≤ en ≤ 65,535
(B1's first two conjuncts and MsgLen). The verdicts above (S3D-1..5) are about the builds and stand; the theorem is true as
stated, with two premises it does not need. Row 851's x86 headline takes `dn_srcInRange_typed` with the bounds from `Placed`
(W's form), so it carries neither. The verdict paragraph's and the Limits' sentences about the new premise are superseded by
this addendum.
**The census of the old sentence's copies (desk ADZ), at this addendum:** annotated in place: this file (the verdict paragraph and
the Limits line), RESULTS-DN-X86-S3B.md (its Limits line, the sentence's origin), STATUS-vir rows 850/851 and a memory card
of the seat record. Left as written, with this addendum as their correction: the pin PREDICTIONS-DN-X86-S3D §1 (a
pin is never edited), the commit messages of 8b892ce0 and 08dabed9, and the bus posts of the 216th head's bank and the 217th
head's result. Carried by GENERATED text until row 851's pin regenerates it: tools/mk_dn_s3d.py's docstring and template, and so
SrcDnT.lean's header and `dn_compile`'s docstring and attempts/SrcDnTRed.lean's header (comment text only; the theorem is
unchanged by this addendum).
