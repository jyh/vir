# DESIGN — STATUS-vir row 749: crc32_z HARDENED (`--poison-join`), before any pin (no Lean)

Written 2026-12-05 by the 179th vir head on local branch `brownfield-layer`, after row 748 (adler hardened, RESULTS-HARDENED-AJ-0
… AJ-3), at PRICE-HARDENED-NEXT item 5's request ("it needs a design … before a price"). Every figure re-derives from the command
named (scratch). Nothing here is a prediction.

## 1. Which term (a CORRECTION to the price's census)
The plain crc32 chain through x86 (GreenCrc32Cv, GreenCrc32CvV, S2B/TypedCv … SrcCv … X86Cv, the witness X86WitCr) is over
`TL_crc32_cv`. Its flags are not written down; they are DERIVED by reprint: of eight candidates (two objects × four flag sets),
exactly `python3 -I tools/llvm2s1.py object-CRC32/crc32_z.O0.ll --layer --no-default --cap-var` reprints
Brownfield/TL_crc32_cv.lean byte for byte (`cmp` 0; the other seven differ) — adler's flags. T, measured:
| flags added to the cv chain's | loads | `.letE` | `.letOp` | stores | statements |
|---|---|---|---|---|---|
| none (control: = TL_crc32_cv) | 18 | 18 | 108 | 0 | 0 |
| `--poison-join` | 27 | 36 | 117 | 0 | **9** |
| `--movechk --poison-join --movechk-formed` (the price's census) | 1,792 | — | — | — | 512 |
| `--movechk-join --poison-join` | 36 | — | — | — | 9 |

**The hardened twin of the cv chain is `--cap-var --poison-join`: 9 statements, one per BYTE read of buf.** The price's 512 (and
its "510 in one block, the table reads") belongs to a `--movechk` term no crc32 proof walks: movechk's per-store continuation
copies multiply block 4's reads (1,792 loads). The table reads (`crc_table[…]`, 32-bit) take NO statement at any flag set here.
T ACCEPTED: 10 blocks, `arrays=[]`, 0 `FAULT`.

## 2. Where the statements are (tools/poison_census.py)
| block | statements | loads (plain → hardened) | L2 safety (GreenCrc32Cv) | L2 value (GreenCrc32CvV) | stage 3 (SrcCv) |
|---|---|---|---|---|---|
| 4 (the unrolled `while (len >= 8)`: eight rounds, each one buf byte and one table read) | **8** | 16 → 24 | `v3` (the loop lemma steps one trip INLINE) | `u4` (one trip, its own lemma) | `s4` + `s4b` (cut after 55 bindings) |
| 7 (the tail's one-byte loop) | **1** | 2 → 3 | `v6` | `u6` | `s6` |

## 3. What the port needs beyond renames (row 748's pattern, measured there)
- **Byte facts.** Block 4's trip reads buf at `o + 0` … `o + 7`: 9 facts (`b + o` beside `b + (o + 0)`, then `b + (o + 1)` …
  `b + (o + 7)`), each one `hbyte` application from the trip's bounds; block 7: 2. In `u4` the offset is `↑j` (as adler's V3/V4).
- **Three stepper twins, none in the tree.** GreenCrc32Cv walks with `vrunC` (12 uses; `vstepC` = `vstep`, or a table read by
  `ldR rfl (and255 _)`), GreenCrc32CvV with `vrunCV` (12; over `vstepV`), SrcCv with `vrunR` (11) and a hand `iterate 52 (vstepR;
  …)` (SrcR's in-range stepper: srcR_ld, no ldR). Each twin is its stepper first, then StepJ's poison alternative, as StepJB built
  `vstepJ` from `vstep` (row 748): `vstepCJ` (+ `letIteT_rule`), `vstepCVJ` (+ `letIteT_rule`), `vstepRJ` (+ `srcR_pj`,
  `srcR_ret`). One macros-only module. (Check each stepper's USES, not its definition lines: row 748's design counted a
  `vrunRSA` that was defined and never used, DESIGN-ADLER-HARDENED ADDENDUM 4.)
- **Stage 3's count and cut, derived:** s4's hand walk is `iterate 52`, then two `srcR_mopB` erasures and one `vstepR` = 55
  bindings to the cut. Four rounds lie before the cut, each gaining one statement that costs 4 in-range steps (`srcR_pj`, its else
  arm's `letE`, its load at −1, its `ret`: row 748's model, exact by AJ-1's red B), so the hardened walk is **`iterate 68`** and
  the cut is **59** (= 55 + 4). tools/split_block_cv.py on the `--poison-join` print at 59: LIVE `0:binding58 1:binding57
  2:binding56 58:binding0 59:state 60:fixatom`, the plain's shape at 55 relative to the cut (at 58 and 60 it is not).
- **The named risk is heartbeats in block 4,** as for adler: the plain stage-3 walk of block 4 was 247,954 whole and is cut in
  two (132,909 + 115,045, RESULTS-S2B-SRC-A); adler's DO16 parts grew 2.2–2.9× hardened, its L2 trips 1.7×. And `v3` steps
  block 4's trip inside the loop lemma (adler's `b23` shape).

## 4. The design (arms, with the recommendation)
- **(R) Restructure, then measure:** the hardened GreenCrc32Cv takes block 4's trip out of `v3` into its own `v4body` (`u4`'s
  shape: a continuation hypothesis); every file holding a block-4 walk (GreenCrc32CvJ, GreenCrc32CvVJ, SrcCvj) is measured DRY
  by tools/hb_dry_concat.py --skip-kernel before its pin.
- **(A)** a disclosed `maxHeartbeats 400000` on a declaration whose measured need is 200–400k (row 748 took it twelve times);
- **(B)** a finer cut of block 4 (two rounds a part, cuts derived the same way) where a need exceeds 400k.
**Recommendation: (R), then (A) under 400k and (B) above,** every measurement committed with its pin; the stages and their
generators by row 748's templates (tools/mk_adler_cvj.py, mk_adler_cvj_s123.py, mk_adler_cvj_s4.py, mk_adler_wit_j.py, and
tools/hb_dry_concat.py).

## 5. The price
By row 748's measured costs (13 logs for adler's four pins): stage 0 (the macro module, the L2 files, `v4body`, one dry
measurement): 3–4 logs; stages 1–3 (SrcCv's template is tools/mk_s2b_srccv.py's, one measurement, two reds): 4–5; stage 4a (X86Cv,
and InstCv if it carries the term): 2–3; the witness (X86WitCr's twin, a probe first) and the list: 3–4. **12–16 logs**, (B) at
the top. PRICE-HARDENED-NEXT's "NOT priced by this pattern" no longer holds: at the cv chain's flags crc32 is adler's pattern
with 9 statements.

## What would show this note wrong
a statement outside blocks 4 and 7; a table read that takes one; a stepper the port needs beyond the three twins; a hardened cut
other than 59, or a walk count other than 68, at the measurement build; a block-4 declaration over 400k after (R) (then (B)).
