# PREDICTIONS — STATUS-vir row 594, stage 0b: sum_copy's green triple and value over its frame-cap term

Pinned 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, BEFORE any build of Brownfield/GreenSumCopyFcv.lean.
Stage 0a (PREDICTIONS-SUMCOPY-FCV0, bf-305) is queued, not yet scored. This file's build imports the probe, so a red in stage 0a
reds here too, and this pin says so in advance.

## The object (committed with this pin)
- **Brownfield/GreenSumCopyFcv.lean** (namespace `Brownfield.SF`, 257 lines) is a PORT of row 513's proof over the alloc layer term:
  TLGreen.lean's `loopL`, and TLGreen2.lean's `loopL_exit2`, `fromTag3` and `greenL`. The port is step for step, with four named
  differences:
  1. block 0 has no `alloc`;
  2. block 6, the default, has no `free`, so the post keeps the frame (`PostF`), and tag 6 is six false tests;
  3. a `letRet_rule` step precedes each load and store (T's cap-var `letE`);
  4. the closed entry `eSf'_eq` is spliced from tools/splice_entry_cv.py's output by a replace script.
- **The claim, `greenF`:** for every frame contents g,
  `Triple (RegionAt p L f ∗ RegionAt pb 16 g) (eSf' pb p n) (PostF p pb L f (min n 16))`,
  under `n` in the i32 range, `min n 16 ≤ L` and every cell in 0..255 (BF5's contract). PostF says: the answer is
  `b32 (sumTo f p (min n 16))`, src is unchanged, and the frame holds some bytes.
- **Tools edited before this pin (measured, no build):**
  - **tools/splice_entry.py:26** inserted `tunit` only after `.ofInt .w64`. sum_copy's entry is `.ofInt .w32`, so its first
    splice had no `tunit`. Now the pattern is `.w(?:8|16|32|64)`. The three cv generators' `--check` read IDENTICAL after the
    edit: mk_strlcpy_cv 4 of 4, mk_adler_cv 5 of 5, mk_unesc_d6_cv 3 of 3, each rc 0;
  - **tools/block_map.py** passes `--frame-cap` to T. Its cap-var map of sum_copy is byte-identical before and after (cmp).

## Predictions
| id | prediction |
|---|---|
| CV1 | **GREEN within 3 builds** (target Brownfield.GreenSumCopyFcv, `ticket P2`), judged by `saltbuild EXIT=0`, 0 errors in both orders and no `sorry`. A first-build green is my expectation. The named risks, in order: `eSf'_eq` by `rfl` (strlcpy's needed maxRecDepth 200000, kept); the ite counts at tag 6 under `--no-default`; the `simp only` after each `letRet_rule`. Before any fix, a red's site is READ. A fix is an edit to this file, named in RESULTS. |
| CV2 | `greenF`, `loopF` and `loopF_exit` are on at most [propext, Classical.choice, Quot.sound]. `eSf'_eq` is on [propext] or none. |
| CV3 | **The statement is the alloc proof's, with the frame added:** greenF's precondition adds `RegionAt pb 16 g` to TLGreen2's `greenL`, and its post adds the frame's existential. There is no new hypothesis on n, L or f. |
| CV4 | **Budget and edits:** at most 3 builds and at most 280 lines. After this pin, 0 existing files change except GreenSumCopyFcv.lean's named fixes and this file's addenda. |

## What would show this file wrong
- a step of the alloc proof that does not carry to the frame term with only differences (1)–(4);
- a hypothesis about the frame's contents;
- an axiom beyond the three;
- this file edited after the first build, except by a dated addendum.
