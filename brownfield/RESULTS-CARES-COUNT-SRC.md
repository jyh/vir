# RESULTS — STATUS-vir row 722 cares_count stage 3: cares_count's SrcInRange (PREDICTIONS-CARES-COUNT-SRC, pinned 35c403c)

Scored by the 170th vir head on local branch `brownfield-layer`. The order:
1. the pin, written after the block map was read and BEFORE any Lean was drafted (35c403c, 14:24:14);
2. SrcRW, SrcKv and SrcTypedKv, drafted in scratch after the pin, copied in cmp-equal and committed before any build (f08c9ed,
   14:26:45);
3. bf-429.

**`Brownfield.SRCK.cares_count_cv_srcInRange` is GREEN at the first build** (bf-429: `saltbuild EXIT=0`, 0 errors in both
orders, no `sorry`; SrcRW 4.3 s, SrcKv 10 s, SrcTypedKv 1.0 s). It states `SrcInRange (eKv' name, σ)` from
`σ.R.lookup name = some Ln` and `Ln ≤ 2 ^ 60` alone, the size function's hypotheses; `S2BS.kv_srcInRange_typed` carries it to the
typed instance. With stage 2's `kv_compile_noovf`, every premise of S2B's theorem for cares_count is now discharged.

## Scored
| id | measured | verdict |
|---|---|---|
| KR1 | `SRW.srcR_mopW` on `[propext, Classical.choice, Quot.sound]`, from `MOp.apply_ty` and `Const.asBits_of_ty`; its premises are the arguments' values, the result TYPE (`q.res = .bits w`) and the arguments' range, with no fact about the op's success. `ctl_add_fails` (the add at 2³¹ − 1 is `none`) by `decide`, on `[propext, Quot.sound]`; the stuck example checked by `srcR_mopW` and `srcR_ret`. | **HOLDS** |
| KR2 | GREEN with exactly `hf` and `hLn` (SrcKv :169–170): no cell value, no NoZ, no zero byte, no count bound. | **HOLDS** |
| KR3 | One block per declaration (k10R, k9R, k8R, k7R, k6R, k5R, k4R, k3R, k2R, k1B, k0R). **Split:** every two-way closing `first` (k8R, k7R, k3R, k2R, k1B) ran BOTH alternatives (the linter reports an unexecuted alternative only at k10R :57:57, the `ret` closer carried from SrcZv), so blocks 1, 3, 7, 8 (negated) and 2 (data) each left two branch goals. **Decided:** k6R and k4R end in ONE `exact`, and the build has 0 errors, so each movechk guard left one goal. Blocks 5 and 9 by `srcR_mopW` (k5R, k9R); every other op by `vrunRSN`. Block 8's `p + (−1)` index closed inside `vrunRSN` (no chain lemma matches −1). | **HOLDS** |
| KR4 | `kv_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma added. | **HOLDS** |
| KR5 | **1 build** (≤ 3), `ticket P2`, on committed sources. SrcRW 51 lines (≤ 60), SrcKv 182 (≤ 220), SrcTypedKv 21 (≤ 25). No heartbeat limit set in the three files. | **HOLDS** |
| KR6 | `git diff --name-only --diff-filter=MDR 35c403c..HEAD -- '*.lean' brownfield/tools/` lists 0 files; the stage ADDED three files. Every printed lemma is within the three axioms. | **HOLDS** |
| KR7 | k1R closes by strong induction on (Ln − p).toNat (the file's one `induction`, :144), with the invariant 0 ≤ p ≤ Ln alone. | **HOLDS** |

**7 of 7 HOLD.**

## Warnings (linter, recorded, not silenced)
- "automatically included section variable(s) unused": k10R and k5R (`hf`, `hLn`), k2R and k1B (`hLn`). The section's
  `include hf hLn` adds both to every block lemma; these walk no Int arithmetic past a load. The callers pass them.
- k2R :120 and k1B :129: `h0` and `hpL` "not explicitly referenced". Block 1's and block 2's loads are at p itself, and the load's
  own success gives the bound their successors need, so neither premise is read there. They stay in the signatures because
  k1R passes them; a later cut may drop them.
- k10R :57:57: the `srcR_ret` closer by `hinr` never ran (the `ret`'s atom is prim-free), as in SrcZv :53:57.

## Reading
- **The first S2B source-range proof with a checked op on a symbolic word.** `srcR_mop` steps an op only when its answer
  computes, so the count's two `len++` (`chk addNsw .w32`) could not be stepped. Bank 169's sketch would have carried the exact
  count under a 2³⁰ region bound. The pin took a generic rule instead: a word op that may fail is in range when its continuation is
  in range at every word, because an overflow is a stuck run. len is erased, and the claim keeps the size function's 2⁶⁰ bound,
  so stage 4 needs no new hypothesis. The fallback (the sketch) was not needed.
- The rule's control shows its domain is real: at 2³¹ − 1 the add is `none` (`ctl_add_fails`), and the rule proves that stuck
  configuration in range.

**Next:** stage 4 (cares_count's value at x86, by G, X86Zv's shape), pinned first.
