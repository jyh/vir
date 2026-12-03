# RESULTS — STATUS-vir row 600, stage 3: m2's SrcInRange (PREDICTIONS-M2-SRC, pinned 78a669a)

Scored by the 136th vir head on local branch `brownfield-layer`. Every file was committed before the build that read it:
1. the pin (78a669a), after block_map's read of m2's cap-var term;
2. SrcMv, SrcTypedMv and the red (d393145);
3. bf-328 RED, bf-329 (the red), the probe f3e8378 → bf-330;
4. fix F1 (ec785dc), then bf-331 RED;
5. fix F2 (656a390), then bf-332 GREEN and bf-333 (the red).

**`Brownfield.SRCM.unesc_m2_cv_srcInRange` is GREEN** (bf-332: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; SrcMv
42 s, SrcTypedMv 1.3 s).
- It states: on every store σ with `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`, m2's closed cap-var instance `eMv'` evaluates
  in-range atoms at every configuration of its ⟶₂ run.
- `Brownfield.S2BS.mv_srcInRange_typed` carries it onto the typed S2B instance.
- Both, and every printed block lemma (y9R, y8R, y1B, y1R), are on `[propext, Classical.choice, Quot.sound]`.

## The red, the probe and the two fixes
- **bf-328 (EXIT=1):** ONE error, SrcMv :56:4, y9R's `t ≠ 0` arm (the default block mvRet): a `simp` whnf heartbeat timeout
  inside `vrunRSN`. The `t = 0` arm and the other nine block lemmas were on the three axioms. bf-329 (the red over the same file)
  fired at y1R as pinned, plus that inherited site.
- **My first reading was WRONG.** I named the depth-3 probe offset `sub[add[add[t,1],−1],1]`, which no hinr fast path covers.
  The probe (tools/mk_srcmv_y9_probe.py) cut the arm after k = 1..10 steps, each cut its own theorem at the default limit. **bf-330:**
  c1–c9 elaborate, so step 8, that very probe load, passes. c10 (the tenth step, the final store) and cfull time out; cz (the
  `t = 0` arm) is green. The arm's ten in-block steps cross the per-declaration budget. Whether the tenth step is costly ALONE was
  not measured: the cut worked, so it was not needed.
- **F1 (a CUT, no raised limit):** the tail after the default's first store, spliced VERBATIM from mvRet's text as `mvTl` by NEW
  tools/splice_m2_tail.py. The tool refuses unless the tail's free indices ⊆ {state, fix}; it read LIVE = [4], the state only, and
  its control one binder earlier reads [0, 3]. `y9t` walks the tail. y9R's `t ≠ 0` arm walks five steps and bridges to y9t by
  adler's part pattern (`have h := …; simp only … at h; exact h`). The four cut bindings are substituted in front of the state, and
  the tail reads none of them.
- **F2:** bf-331 (EXIT=1) gave 8 errors, 4 sites × 2 messages, all in y9t's STATEMENT. `.const (.cap ua)` / `.const (.int n)`
  inside my explicit `Tm.subst` chain resolved against `VIRL1.Sig.C`, not `Atom₂`. The proofs still elaborated on the sorried
  statement: y9t's walk raised no error and y9R's bridge closed, as the four vacuous values predict. Each atom was ascribed
  `: Atom₂`, as eMv' writes them. This was a slip: a memory card already says "a show over atoms needs
  (… : Atom₂)".

## Scored
| id | measured | verdict |
|---|---|---|
| MR1 | The claim takes exactly `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`: no user_args region, no Lu, no zero byte (`hzc`), no size bound, no cell value. That is D6's set. t is bounded by o through the map's `0 ≤ t ≤ o ≤ Lf`. | **HOLDS** |
| MR2 | No new rule: SrcR, SrcRS and SrcRN are untouched, and vrunRSN/vstepRSN walk every block and both parts of the default. The negated tests at blocks 1 and 3 meet vstepRSN's negated-constant split BEFORE any deciding rule (by the stepper's order, read from the source, not instrumented). The default's `t + 1 − 1 = 0` is decided per case after `by_cases t = 0`. | **HOLDS** (the "never decided" half by construction) |
| MR3 | ONE loop and ONE measure hold: y1R by strong induction on (Lf − o).toNat, walking nothing. But the default block took TWO declarations (y9R's `t ≠ 0` arm, part 1 of 2, and y9t, part 2), because its ten steps cross the per-declaration budget. 11 walking declarations for 10 blocks. | **PART FALSE** |
| MR4 | `mv_srcInRange_typed` is one application of `ST.srcInRange_transfer` with the three link lemmas. | **HOLDS** |
| MR5 | The claim and the typed transfer are on `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| MR6 | **Lines:** SrcMv 190 ≤ 200, SrcTypedMv 20 ≤ 25. No `set_option` in either file, no limit raised, every red's site read before its fix. **Runs:** green at the FOURTH saltbuild run on the target (bf-328 red, bf-330 probe, bf-331 red, bf-332 green), not ≤ 3. | **PART FALSE** (runs) |
| MR7 | `git diff --name-only --diff-filter=MDR 78a669a..HEAD` lists 0 files. | **HOLDS** |
| MR8 | The red (y1R's measure `o.toNat`), regenerated from the fixed file: bf-333 `saltbuild EXIT=1`, exactly ONE error, at y1R (:157:29, the first `by omega` inside H8, the decrease obligation); 0 elsewhere, in both orders. Its first run, bf-329, read 2 because y9R's site was inherited. | **HOLDS** |

## Warnings in the new files (linter, recorded rather than silenced)
- y9t: "automatically included section variable(s) unused" (`include hf hLf`).
- Both `ret` lines: the `first`'s fallback `srcR_ret (by hinr …)` is "never executed" (the first alternative closed).
- y9R's bridge simp: three unused arguments.
- y1B: `hoL` unreferenced (:139).

## Reading
- **The map was right, and the budget was the surprise.** The pinned shape held: one loop, one measure, t ≤ o, the claim on
  from's region alone. The stage's cost came from one block that is LONGER than any D6 block. With t free, every in-range check
  takes hinr's closing simp, and the default's ten steps do not fit one declaration. Its `t = 0` arm, all constants, fits easily.
- **A cut is cheap when the tail reads only the state.** splice_m2_tail.py makes that a checked fact (LIVE), and it is what makes
  the four cut values irrelevant. bf-331 showed it directly: the bridge closed even with those values sorried.
- **m2's chain to here:** 12 runs, bf-322 … bf-333. Stages 0a, 0b, 1 and 2 were green at their first build; stage 3 at its fourth.
