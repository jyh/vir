# STATUS-vir row 573, stage 2: SrcInRange over `eCv'` by R-STEP — PARTIAL results against PREDICTIONS-S2B-SRC-A (3987327)

Written 2026-12-01 by the 127th vir head on local branch `brownfield-layer`. **The stage is OPEN.** It is scored here as it stands at
this head's bank, and a later head finishes it.

## Where it stands
- **SrcR.lean (generic) is GREEN** (bf-232's receipt does not cover it, so bf-231's file-level build is the latest: no error in SrcR). It contains:
  - the R-STEP rules: `srcR_det`, `srcR_ret`, `srcR_ite_*`, `srcR_letRet`, `srcR_mop`, `srcR_mopB` (value-erasing, under the stated `genOk` policy), `srcR_ld`, `jumpR`, and `dispatchR`/`enterR` and their defaults;
  - the side-goal tactic `hinr`. It decomposes structurally, closes a prim-free piece by `noPrim` decided, peels an offset chain by `inR_add1`, and only then runs a two-phase simp;
  - controls: an offset chain at depth 2 and at DEPTH 8, a table index, and a NEGATIVE (`ctl_not_inR`: 2⁶³−1 + 1 is not in range).
- **SrcCv.lean: s9, s8 and s6 are GREEN** (blocks 9, 8, 6 and 7, with the tail byte loop's offset add and table load walked inside the stepper).
  **s4 (block 4, the DO8 body) is RED.**
  - bf-228 (in attempts/, at 1,000,000) showed the walk closing; only the jump's in-range side goal failed.
  - With `inR_add1` that side goal passes standalone (the depth-8 control). But in bf-231 s4's total runs past 1,000,000.
  - s3, s0 and the top theorem inherit s4's sorry, so `crc32_cv_srcInRange` is NOT proved.

## Scored (provisional; nothing here is final)
| id | measured | verdict |
|---|---|---|
| SA1 | SrcR is green at the file level, but after **14 builds** (bf-213, 215, 216, 218, 220–222, 224–227, 229–231, counted from the logs by script, the three attempts/ probes excluded) against ≤ 4. It is **317 lines** (`wc -l`) against ≤ 180. Its closure has none of the originals (it imports NoOvfSrcB only, beside the stepper). | **FALSE** (builds and lines) |
| SA2 | **FALSE.** Beyond the renames, s4 is a new lemma (block 4 split out), s9's ret line changed, and there is a disclosed `maxHeartbeats 1000000` on s4 (arm A). That is well over 8 lines. | **FALSE** |
| SA3 | No side goal is closed by hand in s0–s9; every one is `hinr`'s. That HOLDS for the green lemmas. s4 is open. | **OPEN** |
| SA4 | Not green. | **OPEN** |
| SA5 | Not run (it is pinned after a green). | **OPEN** |

## What was learned (each from a log)
- bf-213/214: macro and termination syntax. bf-215/216: s9's `raiseA` was left folded, and block 3 and block 4 inline ran out of heartbeats, so block 4 got its own lemma.
- bf-219/223 (profiles, attempts/): simp took 37–39 s in s4, with single simps growing 1.3 → 11.7 s round by round (the crc payload).
- `hinr` on the default simp set rewrote the payload. The fixes are a two-phase simp, `noPrim` decided, structural lemmas under `with_reducible`, and `inR_add1` for chains.
- `srcR_mopB` erases data values under `genOk`, so terms no longer grow. bf-227/229 stayed red at 200,000 anyway, so the walk itself costs more than that.
- bf-228 (at 1,000,000): the walk closes. bf-231 (with `inR_add1` inside the per-step tactic): past 1,000,000, so the richer per-step tactic costs more in the walk.

## Next (for the next head; a design fork, not a defect)
- **(A′)** profile s4 per step (profiler threshold 10 ms on the attempts copy) to find the step kind that dominates. A likely cut is to give `vstepR` a dedicated mop alternative with no `hinr` at all (`srcR_mopB rfl rfl rfl (inRL_of_noPrim (by decide))`).
- **(B)** split block 4 by a SCRIPT that prints the configuration after k of its steps. That is a new tool, like splice_entry.py.

The recommendation is A′ first: it is one profile build, and B is a tool.

## Limits
- SrcR's rules are for READ-ONLY steps. A program that stores needs the Triple-level route (SURVEY §3.1 R-TRIPLE).
- `genOk` is a stated policy chosen for crc32's data path. A program whose branch or bound reads an xor/and/shift/zext/narrow `ofInt` result must not use it. Its soundness is not at stake (it is a weakening), but the proof would fail.
