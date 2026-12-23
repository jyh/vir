# RESULTS — STATUS-vir row 596, stage 3: sum_copy's SrcInRange over its frame-cap term (PREDICTIONS-SUMCOPY-SRC, 71df77d)

Scored by the 134th vir head on local branch `brownfield-layer`. The order:
1. the pin (71df77d);
2. SrcSf and SrcTypedSf committed before any build (7cfa094);
3. bf-314 RED (7807f59, with probe 1);
4. bf-316 probe 1 and bf-318 probe 2 (each committed before its run);
5. fix F1 (1fb8cbd);
6. bf-319 GREEN.

**`Brownfield.SRCF.sf_srcInRange` is GREEN** (bf-319: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; SrcSf 6.2 s).
- It states that on EVERY store σ, for every pb, p and n, sum_copy's closed frame-cap instance evaluates in-range atoms at every
  configuration of its ⟶₂ run.
- `Brownfield.S2BS.sf_srcInRange_typed` carries it onto the typed S2B instance.
- Both are on `[propext, Classical.choice, Quot.sound]`, as are y0R–y6R. setWidth8_32 and zextByte are on `[propext, Quot.sound]`.

## Scored
| id | measured | verdict |
|---|---|---|
| SC1 | `sf_srcInRange (pb p n : Int) (σ : Store) : SrcInRange (SF.eSf' pb p n, σ)`. **NO hypothesis**: no region lookup, no bound on n, no cell value. The entry reads n as its i32 value, `(ofInt 32 n).toInt`, by `BitVec.ofInt_toInt`, with its range from `BitVec.le_toInt` and `BitVec.toInt_lt`. The hedges' fallback branches never ran (lint: "this tactic is never executed" ×2). | **HOLDS** |
| SC2 | `git diff 71df77d HEAD` over SrcR.lean and SrcRS.lean is empty: **no new generic rule**. Both loads are the forgetful `srcR_ld`, since no region fact exists in any context. The store is `srcR_stR` with R := σ.R. Both `addNsw` steps are `srcR_mop` with TLOps' `addNsw32`. Two op-level lemmas are new in SrcSf: setWidth8_32, and zextByte (from F1). | **HOLDS** |
| SC3 | Blocks are taken as greenF's: entry → 0 → 1/2 → 3 → 4 → 5 → 3 … → 6. The loop is by induction on `(m − i).toNat`. **But no m < 0 split was made.** y3R's invariant (0 ≤ i ≤ 16, −2³¹ ≤ m ≤ 16, 0 ≤ s ≤ 255·i) carries no `i ≤ m`, so m < 0 is simply the k = 0 case. Blocks 4 and 5 are their own declarations (y4R, y5R), SrcSv's form. | **HOLDS for the walk; FALSE for the m < 0 clause** |
| SC4 | `sf_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's three link lemmas, on the three axioms. | **HOLDS** |
| SC5 | **Lines:** SrcSf **203 > 160**; SrcTypedSf 20 ≤ 25. **Runs:** 4 ≤ 6: bf-314 and bf-319 (the target), bf-316 and bf-318 (probes, audit mode). **No `maxHeartbeats` in either file.** The cure was a named fix (F1), not a cut and not a raise. | **PART FALSE** (SrcSf lines) |

## What happened (a measurement, then one fix)
- **bf-314:** y4R (block 4) ELABORATED, and its KERNEL check hit a deterministic timeout at the default limit (:84:8). The
  second error, `unknown constant y4R` at :97:8, is y3R naming the missing lemma.
- **Probe 1, bf-316** (tools/mk_srcsf_b4_probe.py): block 4 cut after 2, 4, 8, 10, 13 and 16 automatic steps, each cut its own
  theorem at the default limit. All pass. c17 (+ the manual `addNsw`) and cfull time out.
- **Probe 2, bf-318** (tools/mk_srcsf_b4_probe2.py):
  - b16x100k PASSES, so the 16 steps fit in half the budget;
  - c17 at 400k, 2M and 20M reaches **kernel deep recursion** every time, so the cost is the step itself, not a budget;
  - e17 PASSES at the default limit: the same two steps with the zext by `zextByte` (into `ofInt 32 b.toNat`) and the addNsw
    by `addNsw32` on two `ofInt 32` operands.
- **F1** (tools/fix_srcsf_f1.py, spliced from the probe's own text by counted replacements): y4R takes e17's walk, and zextByte
  replaces the unused addNswByte.
- My own slip, caught by its refusal: F1's script first matched setWidth8_32's docstring for zextByte's (a needle prefix). It
  refused before writing, and the needle was narrowed.

## Reading
- **sum_copy needs nothing of its store to stay in range.** strlcpy's int-valued moving offsets needed src's region bound. Here
  every int prim is `0 + toIntS …` of a word, and the counter bounds both addNsw steps whatever the cells hold.
- **The kernel lesson, for the record:** `exact addNswByte …` against the zext operand that `srcR_mop rfl rfl` computed
  (`setWidth` of an `asBits` cast) sent the kernel into deep recursion. Carrying the operand in the lemma's own `ofInt` form costs
  nothing.

## Limits
- SrcInRange is the S2 in-range premise only. Safety and the value are stages 0b and 2.
- `hsrc` is now discharged for sum_copy's typed instance. Stage 4 (PREDICTIONS-SUMCOPY-X86, e8fbb4b) is next.
