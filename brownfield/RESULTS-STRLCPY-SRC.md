# RESULTS — STATUS-vir row 585, stage 3: strlcpy's SrcInRange (PREDICTIONS-STRLCPY-SRC, pinned f6e7ada)

Scored by the 130th vir head on local branch `brownfield-layer`. The order:
1. the pin (f6e7ada);
2. SrcRS, SrcSv and SrcTypedSv committed before any build (e2c4b57);
3. three reds at one site: bf-262 (add862b), bf-263 (a5e84b2) and bf-264 (8ad2286);
4. bf-265 withdrawn while queued (79e0b2a);
5. bf-266 (a probe) and bf-267, red at a MOVED site (9033f69);
6. bf-268 green (c69471f).

**`Brownfield.SRCS.strlcpy_cv_srcInRange` is GREEN** (bf-268: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; SrcSv 28 s).
- It states: on every store σ with `σ.R.lookup s = some Ls`, `Ls ≤ 2⁶⁰` and `(ofInt 64 dsize).toNat ≤ 2⁶⁰`, strlcpy's closed cap-var
  instance evaluates in-range atoms at every configuration of its ⟶₂ run.
- `Brownfield.S2BS.sv_srcInRange_typed` carries it onto the typed S2B instance.
- Both are on `[propext, Classical.choice, Quot.sound]`, as are SrcRS's five rules and every block lemma.

## Scored
| id | measured | verdict |
|---|---|---|
| SR1 | `load_bound`, `store_R`, `srcR_ldR`, `srcR_stR`, `srcR_iteB` are on the three axioms. srcR_ldR and srcR_stR are srcR_ld's proof with `obtain ⟨n, hn, rfl, rfl⟩` (the op fact KEPT) where srcR_ld has `-`. | **HOLDS** |
| SR2 | The claim takes exactly src's region lookup, `Ls ≤ 2⁶⁰` and `dsize ≤ 2⁶⁰`. **No dst region, no zero byte, no cell value.** The scan's bound comes from block 12's load succeeding (`srcR_ldR`). dst's movechk probe loads fall back to the forgetful `srcR_ld`, because no dst fact is in context. | **HOLDS** |
| SR3 | Same blocks, same hand-offs, same inductions: the copy loop by induction on the count, the scan by strong induction on `(Ls − o).toNat`. **But the copy loop's trip is spread over THREE declarations** (s2R0, the last trip; s3R, block 3 and its 4→7→8 arm; s5R, block 5's back edge), where GreenStrlcpyCv1's s2 is one. The reason is the heartbeat budget (below). The two arms' entry states were read from T's jump tuples: block 2 hands `(3, ds, ds, nl', 0, o, o)` and block 3 hands `(5, ds, ds, nl', 0, o+1, o+1)`. | **HOLDS for the walk; PART FALSE for the declaration shape** |
| SR4 | `sv_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's three link lemmas, on the three axioms. | **HOLDS** |
| SR5 | **Lines:** SrcRS **141 > 120**, SrcSv 187 ≤ 220, SrcTypedSv 21 ≤ 25. **Builds:** 6 runs ≤ 8 (bf-262, 263, 264, 266, 267, 268; bf-265 was withdrawn and never ran). Each was `ticket P2` on committed sources. No limit was raised anywhere: the cure was a cut. | **PART FALSE** (SrcRS lines) |

## What happened (three diagnoses, two wrong, then a measurement)
- **bf-262, bf-263, bf-264: ONE error each, the SAME site** (SrcSv :112:33, block 3 in s2R's succ case): a `simp` past 200,000
  heartbeats. A heartbeat timeout is a runtime exception, and `first` does not catch it.
  - My first fix blamed the ite-DECIDING simp and added a branching stepper (bf-263). My second fix blamed `hinr`'s simp on the
    condition's Bool payload and added `inR_of_noPrim rfl` first (bf-264). **Both moved nothing.**
  - The record shows both wrong theories (the commit messages of add862b and a5e84b2). The SrcRS docstrings and the memory card
    were corrected at each step.
- **The mis-design inside the second fix.** Block 3 holds a DECIDABLE movechk guard (`prim .eq [o₂+1, 0]`) before its data test (a
  bare `.var`, a constant after substitution). The all-branch stepper split the guard too, walking an infeasible arm. bf-265 would
  have measured that stepper, so it was withdrawn while queued.
  - vstepRSB now SPLITS a constant condition and DECIDES a `.prim` one, by putting `srcR_iteB (inR_of_noPrim rfl)` before the
    deciding rules.
  - s2R's zero case became its own declaration, s2R0.
- **The measurement.** bf-266 (the probe) and bf-267: block 3 PASSES, s2R0 is green, and the single error MOVES to the END of the
  succ trip (the block-5 entry / the `ih` hand-off, SrcSv :126). So the budget is spent CUMULATIVELY over one trip's blocks, the
  rule a seat card already records. The fix applied it: s3R and s5R.
  - **The probe's own instrument was defective:** this Mathlib spells the command `#count_heartbeats`, and the probe wrote
    `count_heartbeats` (a parse error). So no heartbeat total was read. The run's evidence is the moved site, not a count. The
    tool is fixed (9033f69) and has not been re-run.
- **What I should have done first:** read a seat card before authoring a multi-block trip in one
  declaration, and read the block's code before diagnosing its ite. Both are cheap; I spent two queue waits (~45 min each behind
  O95's P1 rounds) on theories.

## Limits
- SrcInRange is a statement about atoms' ranges along runs. It needs src's region in σ, which compile_x86's caller already supplies
  (EnvRel's lookups).
- vstepRS still contains the ite rules that use `hinr` as a fallback. A future program whose `.prim` condition carries a heavy
  payload would meet the same uncaught timeout.
