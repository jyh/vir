# RESULTS — STATUS-vir row 722, stage 3: cares_size_fixed's SrcInRange (PREDICTIONS-CARES-SIZE-SRC, pinned 83bccaf)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, written after the block map was read and BEFORE any Lean was drafted (83bccaf, 13:58:18);
2. SrcZv and SrcTypedZv, drafted in scratch after the pin, copied in cmp-equal and committed before any build (f1babe2, 14:00:58);
3. bf-419.

**`Brownfield.SRCZ.cares_size_cv_srcInRange` is GREEN at the first build** (bf-419: `saltbuild EXIT=0`, 0 errors in both orders,
no `sorry`; SrcZv 2.4 s, SrcTypedZv 1.0 s). It states `SrcInRange (ZV.eZv' name, σ)` from `σ.R.lookup name = some Ln` and
`Ln ≤ 2 ^ 60` alone; `S2BS.zv_srcInRange_typed` carries it to the typed instance. Both on `[propext, Classical.choice, Quot.sound]`.
With stage 2's `zv_compile_noovf`, every premise of S2B's theorem for cares_size_fixed is now discharged.

## Scored
| id | measured | verdict |
|---|---|---|
| ZR1 | SrcRN, SrcR, SrcRS and the steppers are unchanged (ZR6's diff). | **HOLDS** |
| ZR2 | GREEN with exactly `hf` and `hLn`: no cell value, no NoZ, no zero byte. | **HOLDS** |
| ZR3 | One block per declaration (z3R, z2R, z1B, z0R; the loop z1R in term mode). Block 1's `toIntS` is the explicit `toIntS64` step; the negated test is SPLIT: both alternatives of z1B's closing `first` ran (the linter reports no unexecuted alternative there, as it does for z3R's), so two branch goals remained, and `vstepRSN` takes `srcR_iteB (inR_not_const _)` before any deciding rule. | **HOLDS** |
| ZR4 | `zv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma added. | **HOLDS** |
| ZR5 | **1 build** (≤ 3), `ticket P2`, on committed sources. SrcZv 111 lines (≤ 120), SrcTypedZv 21 (≤ 25). No heartbeat limit raised (none set in the files). | **HOLDS** |
| ZR6 | `git diff --name-only --diff-filter=MDR 83bccaf..HEAD -- '*.lean' tools/` lists 0 files. Every printed lemma is on the three axioms. | **HOLDS** |

**6 of 6 HOLD.**

## Warnings (linter, recorded, not silenced)
- SrcZv :49:0 and :56:0: "automatically included section variable(s) unused" in z3R and z2R: the section's `include hf hLn`
  adds `hf` and `hLn` to every block lemma, and these two walk no load and no `toIntS`. Harmless; the callers pass them.
- SrcZv :53:57: z3R's second `first` alternative (`srcR_ret` by `hinr`) never ran: the `ret`'s atom is prim-free. It is p1's
  y12R closing line, carried.

## Reading
- The first S2B source-range proof whose load index is a `bits` counter read by `toIntS`, not an Int offset in the state. The
  source's own move (an explicit `toIntS64` step at n = ofInt 64 c) made the index the Int c, so the load's success bounded c
  directly and one measure closed the loop; no new rule was needed.

**Next:** stage 4 (cares_size_fixed's value at x86, by G), pinned first.
