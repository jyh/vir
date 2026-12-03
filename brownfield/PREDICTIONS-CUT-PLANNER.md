# STATUS-vir row 610: a stage-3 CUT PLANNER, its rule and its retrospective validation — pinned BEFORE the tool exists or runs

Written 2026-12-02 by the 137th vir head on local branch `brownfield-layer`, after SURVEY-S2B-FIFTH Addendum 2 (as corrected at
9160f9d). **When this file is committed,** no planner exists, and no block of any program has been counted by this rule. The only
count read so far is m2's default block, printed by tools/block_map.py while designing the rule (it is the calibration below, and
it is excluded from the score).

## Why a rule beyond a raw count
The records already refute a raw step count as the predictor:
- adler's DO16 parts of 24 bindings were each green (RESULTS-ADLER-SRC AR3);
- m2's default arm crossed the per-declaration budget at its 10th in-block step (bf-330, RESULTS-M2-SRC).

A step with a FREE offset (an access or test that reads the state) costs far more than a constant one (the card
feedback-block-cut-tail: cz, the constant arm, was green). So the rule counts free steps.

## The rule (pinned)
Read from tools/block_map.py's printout of each program's stage-3 term (`--cap-var` with that program's flags):
- A **STEP** is a line of a block arm, `ite`, `letE` or `letOp`; the `ret` and the JUMP are outside the walk. This is the
  count bf-330's probe used: 10 for m2's default `t ≠ 0` arm.
- A **FREE step** is one of two kinds:
  - a `load` or `store` whose OFFSET operand names a state slot `x.i` (i ≥ 1);
  - an `ite` whose condition names one.
  `letE` lines and `.m` ops are never free.
- A block's score is the most FREE steps on any one arm (an arm runs from the block's head to a leaf, through `ite` branches).
- **The threshold θ is CALIBRATED from m2's probe alone:** θ = the free-step count of m2's default `t ≠ 0` arm, through its 10th
  step (the crossing; c9 elaborated, c10 did not). The tool computes θ; nothing is typed.
- **A block is FLAGGED** (its stage-3 lemma needs a planned cut) iff its score ≥ θ.

## The subject control (pinned)
For each of the six programs, the tool runs T (tools/llvm2s1.py) with the flags it declares for that program. It REFUSES unless the
`--lean` output equals the committed TL file byte for byte:
- crc32 TL_crc32_cv, strlcpy TL_strlcpy_mcv, D6 TL_unesc_packed_fixed_mcv, adler TL_adler_cv, sum_copy TL_sum_copy_fcv, m2
  TL_unesc_m2_mcv;
- each with its own `--name`.

A planner that counts some other term than the one the proofs were about has measured the wrong subject.

## The validation sets (pinned from the RESULTS, before any count)
- **POSITIVES**, the stage-3 blocks that NEEDED a cut:
  - crc32 block 4 (s4 + s4b, RESULTS-S2B-SRC-A SA2);
  - strlcpy block 3 (s2R's succ case, cut over three declarations, RESULTS-STRLCPY-SRC SR3/SR5);
  - adler blocks 18 and 24 (the DO16 walks, cut in four parts each by the pin, RESULTS-ADLER-SRC AR3).
- **CALIBRATION, not scored:** m2's default.
- **REPORTED, not scored:** sum_copy block 4. Its failure was a KERNEL timeout cured by the form fix F1, which a step count is not
  meant to see.
- **NEGATIVES:** every other dispatcher block of the six programs' stage-3 terms. Each was proved by a block lemma with no cut.
  - Should the tool flag a negative, the scorer reads that block's Src file before calling it a false positive. A block found cut
    there for budget reasons moves to the positives, with the reason written. That is a correction of this list, recorded, never
    silent.

## Predictions
| id | prediction | falsified if |
|---|---|---|
| CP1 | **The subject control passes 6 of 6:** T regenerates every committed TL file byte for byte under the flags the tool declares. | a program whose flags cannot be found to reproduce its file |
| CP2 | **θ ≥ 4.** At least four of the arm's ten steps are free (the two probe loads and the two stores at offsets in t), plus the `ite` on t. The exact value is the tool's. | θ < 4 |
| CP3 | **At θ, the free-step rule flags all 4 positives and 0 negatives.** | a positive unflagged, or a negative flagged that is not moved to the positives by the read above |
| CP4 | **A RAW step count, at m2's crossing count of 10, flags at least one negative** (a block with ≥ 10 steps proved whole). That is why the rule counts free steps. | 0 negatives flagged by the raw count (then the raw count suffices, and the free rule is unneeded) |
| CP5 | **If CP3 fails,** no single θ separates the sets: the tool also prints the free-step score of every positive and the highest negative score, so the overlap is visible. The finding is then that stage-3 cost needs a profile (tools/hb_profile.py), not a count. | — (the stated fallback) |

**What would show this file wrong:** a row edited after the tool's first counting run, or a validation set changed without the
recorded read that CP3 names.
