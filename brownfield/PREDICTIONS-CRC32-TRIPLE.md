# STATUS-vir row 555: crc32_z_V1's memory-safety triple at L2 — predictions, pinned BEFORE any Lean

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`, after row 553 (RESULTS-T-CRC32 4706856).
**When this file is committed:**
- no crc32 Lean exists beyond T's generated term, and no build has run;
- the term is `Brownfield/TL_crc32_v1.lean`, written by T at a41be8e with
  `llvm2s1.py object-CRC32/crc32_z_V1.O0.ll --layer --no-default --lean … --name tl_crc32_v1` (16,632 B, 10 blocks: entry,
  if.then, if.end, while.cond, while.body (the 8-fold unrolled round), while.end, while.cond61, while.body62 (one round),
  while.end71, return). Its arguments are (crc, buf, len, crc_table).

## Why the non-movechk term first (a T finding, row 558)
With `--movechk` the same file gives an 855,962 B term, 51× this one. At a moving-slot store T emits `ite (o' = 0) rest (load
[cap, o' − 1]; rest)` (llvm2s1.py :672-674), which DUPLICATES the continuation `rest`. while.body has 8 `*buf++` stores, so its
tail is copied 2^8 times. adler never met this, because its unrolled DO16 indexes `buf[i]` and moves buf once per trip. The
non-movechk triple is proved first, as adler_safe was; the movechk term waits on T row 558 (the probe without duplication).

## Predictions
| id | prediction |
|---|---|
| CS1 | **The claim:** `crc32_v1_safe (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) : Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (eCrcV1 crc b len t) (PostC b t Lb fb ft)`, where PostC says both regions are unchanged, whatever the result. It closes on hlen alone, with no hypothesis on any cell's value, on the three axioms. |
| CS2 | **The structure (GreenAdler's):** one lemma per block entry, using the stepper. Every VALUE slot (crc, retval) is universally quantified (value-free). The unrolled loop runs at while.cond by strong induction on len's toNat, 8 per trip. The tail runs at while.cond61 by induction on len's toNat. Both carry the invariant o + l = len0, 0 ≤ o, len0 ≤ Lb. Each table index is < 256 by the `& 0xff` mask. |
| CS3 | **At most two new lemmas** beyond the definitions and the block lemmas: the mask bound and at most one round lemma. **0 library lines:** Stepper, StepperV and every Green* file are unchanged. |
| CS4 | **≤ 320 lines, ≤ 8 builds** (proof plus reds), each `ticket P2` on committed sources. |
| CS5 | **Two reds, pinned after the green:** (a) the table region given 255 cells (the index 255 load faults); (b) hlen weakened to allow one byte more (the last byte's load faults). Each reds where its fact meets the proof, at lines pinned then. |

**What would show this file wrong:** another hypothesis in the claim; a value-dependent split; a library line; a row edited after
the Lean is committed.
