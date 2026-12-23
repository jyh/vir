# PREDICTIONS — STATUS-vir row 588, stage 3: adler32_z's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`, BEFORE SrcAv.lean and SrcTypedAv.lean exist in the
tree and before any build for them. Stages 0b, 1 and 2 are green (RESULTS-ADLER-CV, -TYPED, -STATICS). Row 586's stage 3
(RESULTS-SUDO-D6-SRC: one build) is the template: one block per declaration, jump states read from T's term first, one measure.

## What the block map shows (tools/block_map.py over T's `--cap-var` term, read before this pin)
- **State:** (tag, adler, len, retval, adler.addr, len.addr, sum2, n, o, CAP_buf, 0), MC's `sA`. o is buf.addr's offset.
- **35 loads, 0 stores, 4 `.prim .not` conditions** (blocks 10, 19, 21, 26). One constant condition (block 6, `buf == Z_NULL`,
  folded to false by T's C2). The data conditions are on bits values.
- **o moves only after a load.** It gains 1 after the one-byte loads (blocks 11, 27), and 16 after the sixteen loads at o … o+15
  (blocks 18, 24). Block 1 loads o + 0 and leaves o unchanged. So **0 ≤ o ≤ Lb** holds at every block entry, from the loads alone.
- **ONE measure bounds all four loops:** 10/11, the do-while 18/19 inside 16 → 17 → … → 20 → 16, 23/24 and 26/27. The measure is
  (Lb − o).toNat. Every pass loads before o moves, so no test is DECIDED for termination. The outer loop at 16 always runs the
  do-while, which loads sixteen bytes before it can leave.
- **A DO16 block is 16 rounds of six bindings:** letE (the cap), load, ofInt 8, zext 8→64, add (adler), add (sum2). Block 24 has
  one more binding first, `len − 16`. At a round boundary only sum2 and adler are live, plus `len − 16` in block 24
  (tools/split_block_cv.py's LIVE lines at 24/48/72 and 25/49/73).

## Measured before this pin (attempts/, audit mode, `#count_heartbeats` with `Elab.async false`; nothing of record)
- **bf-293 (AdlerSrcProbe): a WHOLE walk of a DO16 block by SrcRN's vrunRSN is about twice the limit.** Block 18 costs 392,541
  heartbeats of elaboration (`debug.skipKernelTC`), 546,073 with the kernel. Block 24 costs 395,378 and 554,206.
- **bf-294 (AdlerSrcProbe2): the data value is NOT the cost.** SrcR's note on `genOk` (bf-219/223) named the growing data value.
  `srcR_mopA` erases EVERY bits `.m` result to ANY word. With it, the walks cost MORE: block 18 528,293, block 24 536,724.
- **bf-295 (AdlerSrcProbe3): the cost is LINEAR in the bindings walked.** Block 18's first 18, 36 and 48 bindings cost 77,337,
  147,540 and 192,188: 20 %, 38 % and 49 % of the whole, against 19 %, 38 % and 50 % for linear. A remaining-text model predicted
  34 %, 59 % and 75 %, and is refuted. So a step costs about 4,100 heartbeats wherever it sits, and a cut divides the cost.
  Half a block (48 bindings) is 192,188, too close to the limit once a bridge is added; a quarter is about 98,000.
- `vnorm` is a `simp only` over the whole goal (Stepper.lean:146–149). Despite that, its pass is not what dominates.

## The object
- **`tools/SrcAv.lean.template`** (committed with this pin) holds every proof, written by hand in SrcUv's shape. It has six
  placeholders, one per cut. **`tools/mk_srcav.py`** (committed with this pin) splices tools/split_block_cv.py's TEXT into each,
  taken whole, and REFUSES when the LIVE line differs from the one the template names. A mutant template (one LIVE index changed)
  reads rc 2 and writes nothing. Its dry run writes 517 lines, 53,150 B.
- **`Brownfield/S2B/SrcAv.lean`** (namespace `Brownfield.SRCA`; tools/mk_srcav.py's output):
  - `SRAv R b k …` (block k's entry is in range on every σ with σ.R = R), and `goR`, `goRR` (block 30, the default), `jR` over
    `FatAv`;
  - **`srcR_mopA`**, NEW and generic: SrcR's `srcR_mopB` without its `genOk` policy. That policy excludes `.bin .add`, and the
    proof does not use it. Here it erases only the words that cross a cut, and binding 0 of block 24;
  - `substSeq`, SrcCv's generic three lines, copied so crc32's files are not imported;
  - **ONE block per declaration**, z0B … z30, except the two DO16 blocks. Blocks 18 and 24 are FOUR declarations each:
    - block 18: z18, then z18p1, z18p2, z18p3, cut at 24, 48 and 72 bindings;
    - block 24: z24, then z24p1, z24p2, z24p3, cut at 25, 49 and 73 bindings;
    - each part walks 24 bindings (25 for z24), by `iterate 22 (vstepRSN; …)` and two `srcR_mopA`;
    - each part bridges to the next by crc32's s4 form (`have h := next …; simp only […] at h; exact h`), on the next part's
      statement `SrcInRange (substSeq [ANY sum2, ANY adler, (ANY len − 16,) state, FatAv] (raiseT tail), σ)`;
    - the last part walks to the jump with `vrunRSN`;
  - the four loops (z10L, z18L inside z16L, z23L, z26L) by strong induction on (Lb − o).toNat, assembled in term mode, walking
    nothing;
  - **`adler_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedAv.lean`**: `av_srcInRange_typed`, one application of `ST.srcInRange_transfer` with stage 2's
  `av_frag_eAv'`, `av_frag_typed` and `av_lowerT_link`.

## The claim
`adler_cv_srcInRange (adler b len : Int) (Lb : Nat) (σ : Store) (hb : σ.R.lookup b = some Lb) (hLb : Lb ≤ 2 ^ 60) :
SrcInRange (AV.eAv' adler b len, σ)`

## Predictions
| id | prediction |
|---|---|
| AR1 | `srcR_mopA` is green on at most [propext, Classical.choice, Quot.sound], by `srcR_mop` and no lemma about any value. |
| AR2 | **The claim is GREEN with exactly the hypotheses above: no len bound, no adler bound, no cell value**, as D6's took only from's region. o is bounded by the loads, never by len. |
| AR3 | **One block per declaration, except the two DO16 blocks, which have four each.** No declaration walks more than 25 bindings of a DO16 block, or more than one block. The four negated tests are split by vstepRSN's `inR_not_const`. No test is decided for a measure. The loops walk nothing. |
| AR4 | `av_srcInRange_typed` is one application of `ST.srcInRange_transfer`. No ⟶₂ lemma about adler is added. Every printed lemma is on the three axioms at most. |
| AR5 | **No declaration exceeds the heartbeat limit, and no limit is raised.** By bf-295's rate, a DO16 part is about 98,000 plus its bridge's one `simp only` over the next tail. This is a DERIVATION, not a measured prediction: tools/hb_profile.py cannot read a file with macros and `include`, so the parts are not profiled in this stage. |
| AR6 | **Budget:** SrcAv ≤ 560 lines (the dry run is 517), SrcTypedAv ≤ 25. **≤ 8 builds** at P2 on committed sources. The bridges are the risk: crc32's one bridge took several. Before any fix of a red, its site is READ: the error line, and for a bridge, the goal against `h`. A heartbeat red gets a `#count_heartbeats` probe before a fix. A red is fixed in the TEMPLATE, and the file is regenerated; it is never edited by hand. |
| AR7 | **0 edits to existing files after this pin:** `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files, except tools/SrcAv.lean.template when a red is fixed there (each such edit is named in RESULTS). |

## What would show this file wrong
- a block that needs a cell value, a len bound or an adler bound to stay in range;
- 0 ≤ o ≤ Lb failing at a hand-off (an o increment that I misread from the map);
- a negated test that has to be DECIDED for the measure;
- a hypothesis beyond the two;
- any axiom beyond the three;
- a raised heartbeat limit;
- a hand edit to SrcAv.lean;
- this file edited after SrcAv.lean exists.
