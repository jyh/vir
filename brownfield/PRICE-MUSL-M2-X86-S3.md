# PRICE — M2 at x86, stage 3 RE-PRICED (STATUS-vir row 874), with its design, before any stage-3 Lean for M2

Written 2026-12-07 by the 234th vir head on local branch `brownfield-layer`. No Lean: a price and a design, not a result.
PRICE-MUSL-M2-X86 asked for this re-price ("Re-price at S3, the stage the map says is a re-aim rather than a port"). Figures
marked MEASURED are printed by the committed tools named beside them; the step estimates are ESTIMATES.
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.

## Measured (no Lean)
- **M2's 28 blocks, read whole** (`python3 -I tools/block_tree.py dn_m2_j 0 … 27` → logs/block-tree-dn-m2-j.out, CP1
  IDENTICAL; the slots are v1.1.1's
  `sDn1`, GreenDn1H.lean:39). Two loops. The OUTER loop is musl's `for (;;)`: b6 (for.cond) … b26 → b6, with two back paths,
  the POINTER path b9 → b11 → b13 → b26 (b13 writes p := 0 + toIntS (sext j)) and the LABEL path b14 → b15 → b16 → b18 → the
  copy loop → b21 → b25 → b26. The INNER copy loop is b19 ⇄ b20 (`while (--j)`), exiting to b21. Every exit is the return b27.
- **The outer loop has no counter.** v1.1.2's outer loop (rows 850's d7L) was by strong induction on its iteration counter i
  (end + 1 − iv at a ghost iv, b7 decided by cases, b29's `i + 2`). M2 is v1.1.1 patched: no i, no b7/b29 pair, so that
  induction does not exist here. This is the part of stage 3 that is NOT a re-aim.
- **Stage-3 size** (object-MUSL/price-863-dn_m2_j.out, weighted_planner): WALKED sum 1,643,180, flagged b9 216,284, b20 233,503,
  b21 240,132: **exactly** v1.1.2's b11, b22, b23 readings (price-839-dn_v2_j.out), whose actual needs at S3b were d22R and d3R
  400,000 and d23R 800,000 (RESULTS-DN-X86-S3B). The copy blocks are the same code, so the same budgets are expected there.
- **Checked ops:** b9 `chk shl … 8` (v1.1.2's b11, stepped by srcR_mop's `rfl`); b15 `chk addNsw (zext b) 1` (v1.1.2's b17,
  srcR_mopW); b18 `chk subNsw space j` and b19 `chk addNsw j (−1)` (free words: srcR_mopW, as v1.1.2's b21). No `i + 2`.
- **Undecidable guards to split after the run:** b7 `p + 1 = end`, b13 `0 + ix = 0` (ix from j, with the sext bound `sxBP` in
  context, v1.1.2's b15 exactly), and the movechk guards of b20/b21 (decidable from 0 ≤ p, 0 ≤ dest.addr as in v1.1.2).
- **One compare must be DECIDED, not split:** b11's `sle (ofInt 64 (p − 0)) (sext 32 64 j)`, M2's one changed token (v1.1.1
  tests j against `end − base`, M2 against `p − base`). M2's L2 proof decides it by `sle_sx` (GreenDnM2H `u11`); stage 3 needs
  the same fact, `j.toInt < p` on the path to b13, for the measure below.

## The design for the outer loop (the new part)
**Strong induction at b6 on the lexicographic measure (Ld − dest.addr, p)**, as one Nat:
`M = (Ld − da).toNat · 2^62 + (p + 2^60).toNat`, under the frame's region (v1.1.2's RD: −2^60 ≤ p ≤ 2^60, 0 ≤ da ≤ Ld).
- POINTER path: da unchanged, and p' = j.toInt < p by b11's decided compare, so M' < M. (p' may be negative; the region keeps
  p' + 2^60 ≥ 0, so no fact about j's sign is needed.)
- LABEL path: every copy iteration and b21 write dest at da and step da + 1 (dest's probes and store give da < Ld there), so
  the next b6 sees da' ≥ da + 1 with da' ≤ Ld; then M' ≤ (Ld − da − 1) · 2^62 + 2^61 < M whatever p' is.
- The copy loop is v1.1.2's d21L (strong induction on (Ld − da).toNat) with ONE change: its exit hypothesis is stated for every
  da' ≥ da₀ (the da at which the loop was entered), and each recursive call keeps the bound. No value of j, J or space is
  tracked: the measure needs neither `space` nor the label length (an alternative, p + 2·space, would need J's value carried
  through the copy loop, which no stage-3 stepper keeps).
**What would show this design wrong:** b11's compare not decidable at stage 3's state (p only in ±2^60, j a free word) with
`sle_sx`'s premises; da not monotone on the label path (a store not at da); a block on the label path whose RD region premise at
b6 cannot be discharged at the jump (da' ≤ Ld).

## The steps (ESTIMATES in logs; v1.1.2's actuals beside)
| step | what | logs | v1.1.2's |
|---|---|---|---|
| S3p | a PROBE (hand-written; examples end in `sorry`): b11 decided by cases with sle_sx at stage 3's state; b13 with sxBP; b18, b19 by srcR_mopW; b0's clamp split; the heartbeats of b9, b20, b21 | 1 | 1 |
| S3b | the frame and the block lemmas GENERATED from M2's term (tools/mk_dn_s3b.py re-aimed: the jump tables are derived; the hand-written block list re-keyed to M2's numbering), the arm red first, the budgets by the pinned rule; the two loops (SrcDnM2L.lean, hand-written: the measure above) | 2–5 | 5 |
| S3d | the top (`ofInt 32 space` then the jump into the frame) and `dnM2_compile` with hsrc discharged, a red first | 2 | 2 |
| **total** | | **5–8** | 8 |
The row 872 price said 3–8 for S3; this re-price narrows it to 5–8. The whole M2 x86 chain stays inside 12–29.

## LIMITS
A design read from T's term and v1.1.2's stage 3, not proved; the measure argument is a paper argument until S3b builds; the
weighted figures carry their own LIMITS lines (price-863's output). Block numbers are M2's (dn_m2_j); v1.1.2's are named as such.
