# PREDICTIONS — STATUS-vir row 573, stage 2: SrcInRange over `eCv'` by R-STEP (SURVEY-S2B-SEMANTIC §3.1)

Pinned 2026-12-01 by the 127th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage. Stage 1
(PREDICTIONS-S2B-ENV) was in flight: its sources were committed, and bf-212 was queued and not yet read. This stage does not
depend on stage 1's outcome. It imports neither StaticsCv nor EnvCv.

## The objects (each committed before its first build)
- **`Brownfield/S2B/SrcR.lean`: GENERIC rules for `SrcInRange` on read-only steps.** They name no program, and their inputs are
  ⟶₂ facts only.
  - `srcR_det`: one deterministic step whose head is `HeadInR`.
  - `srcR_ret`.
  - `srcR_ite_true`/`_false`, `srcR_letRet` and `jumpR`: through the existing `det_ite`/`det_letRet`/`det_app`.
  - `srcR_mop`: a layer op, store unchanged, with the computed constant.
  - `srcR_ld`: a load. The continuation is proved for EVERY loaded int, so no region fact is needed.
  - `dispatchR`, `dispatch_defaultR`, `enterR` and `enter_defaultR`: Stepper.lean's four, with the same induction.
  - A stepper `vrunR`: vstepC's alternatives with these rules. Every `HeadInR` side goal is closed inside it by one tactic, `hinr`:
    simp over the atom evaluators, then `omega`, or the corollary of `and255`.
  - SrcR imports `Brownfield.S2B.NoOvfSrcB` (for the `SrcInRange` that compile_refines_noovf's B copy names), plus the stepper.
- **`Brownfield/S2B/SrcCv.lean`:**
  - `SRCv` (block k's entry is in range on σ);
  - `goR`, `goRR` and `jR` over FatCv;
  - `s9`, `s8`, `s6`, `s3` and `s0`;
  - `crc32_cv_srcInRange (crc len b g : Int) (σ : Store) (hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60) :
    SrcInRange (CVS.eCv' crc b len g, σ)`.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SA1 | SrcR.lean is GREEN within ≤ 4 builds and is ≤ 180 lines. Every theorem prints axioms within `[propext, Classical.choice, Quot.sound]`. Its import closure (tools/import_closure.py) contains NONE of VIRC.Compose, S2, Sim2, NoOvf or NoOvfSrc. | EXIT lines, axioms lines, `wc -l`, the closure tool |
| SA2 | **The re-run hypothesis.** s0, s3, s6, s8 and s9 are GreenCrc32Cv's v0, v3, v6, v8 and v9 (GreenCrc32Cv.lean:48–107, the section) under these renames: `TCv`→`SRCv`, `goCv`→`goR`, `goRCv`→`goRR`, `jCv`→`jR`, `vrunC`→`vrunR`, and the bound `Lb`→`B` (`hL : len ≤ B`), with the section variables changed to `(b t : Int) (B : Nat) (σ : Store)`. Once those renames are undone, **at most 8 lines** differ from v0–v9. | `diff` after a rename script |
| SA3 | No `HeadInR` side goal is closed by hand in s0–s9. Each one closes inside `vrunR`, `goR` or `jR` (by `hinr`). The arithmetic is two facts only: the offset bound (`omega` from `0 ≤ o`, `o + la = len`, `len ≤ B`, `B ≤ 2⁶⁰` and the block guard) and the table index (`and255`). | the file: 0 side-goal bullets beyond v0–v9's own |
| SA4 | `crc32_cv_srcInRange` is GREEN, on axioms within the three, within ≤ 6 builds of SrcCv.lean counted from its first. Together with SA1, the stage is ≤ 10 builds. | EXIT and axioms lines |
| SA5 | **A mutant, pinned after the green and before its run.** `hB` is weakened to `≤ 2 ^ 64`. The build is RED, with errors only inside s3 and s6 (the offset adds of blocks 4 and 7 and their jumps). s8, s9, s0 and the top theorem carry no error of their own. The exact count and lines are computed from the green file at the pin. | the error lines, both orders |

## What would show this wrong
- SA2 needs more than 8 edited lines: the HeadInR obligation does not ride inside the stepper. The R-STEP route's re-run rate is
  then the real price for the other read-only programs.
- SA5 reds in s8, s9 or s0: an add outside blocks 4 and 7 needs the bound, which contradicts SURVEY §3.0's reading.
- SA1 needs the original chain modules: the B namespace clash returns at this stage.

## Limits
- This is over `eCv'` (tunit annotations). Carrying it to the typed instance is stage 3 (SURVEY §3.2).
- It is for every σ, because no load's value matters to in-range-ness here. That is a fact about crc32's term (§3.0), not a
  general one.
- Builds are brownfield (O111): ticket P2.
