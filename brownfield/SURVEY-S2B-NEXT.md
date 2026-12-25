# SURVEY — STATUS-vir row 582: the next program through the x86 edge (after crc32_z's crc32_x86)

Written 2026-12-02 by the 129th vir head on local branch `brownfield-layer`, after RESULTS-S2B-COMPOSE.
**A SURVEY, not a scored census:** nothing here is a prediction. The counts are by script: tools/s2b_next_census.py, run from
brownfield/, rc 0. The script reproduces row 570's control exactly: crc32_z.O0.ll reads letOp 108 = 90 `.m` + 18 load.

## 1. The cost shape of each cap-var term (T at HEAD, layer mode, `capvar=True`, the default join)
| program (.ll) | letOp | `.m` (one SrcInRange obligation each) | load | store | alloc / free | notes |
|---|---|---|---|---|---|---|
| crc32_z (done) | 108 | 90 | 18 | 0 | 0 | the baseline: 51 builds for rows 568–580 |
| **strlcpy** | **18** | **14** | 2 | 2 | 0 | the smallest; stores; green triples exist (GreenStrlcpy1/2, V1/V2), NOT over the cap-var term |
| unescape_one (sudo d6), 6 variants | 26–39 | 17–29 | 6–7 | 3 | 0 | the real-bug program; `unescape` and `unescape_fixed` themselves are REJECTED by T (`ptr slot av holds add.ptr`) |
| adler32_z, _V1 | 210 | 175 | 35 | 0 | 0 | about 2× crc32's arithmetic |
| adler32_z_V2 (+ nonuw) | 312 | 277 | 35 | 0 | 0 | |
| sum_copy, plant_R1, plant_R2 | 20 | 15 | 2 | 1 | **1 / 1** | an alloc and a free: these need Addendum 7's bump allocator (row 584) |
| *.O1 (3) | REJECTED | | | | | outside the first subset (`select`) |

The script's `fix` column reads 0 on every row. That is a defect of my walk (the dispatcher's node is not named `fix` in T's term),
not a measurement, so it is left out of the table.

## 2. What crc32_z's chain cost, by stage (bf builds each stage's RESULTS file cites)
- cap-var green triple + value: RESULTS-CRC32-CV / -CV-VALUE, bf-196..203.
- the TypingB derivation: bf-207.
- statics: bf-208..209.
- transfer: bf-210..211.
- stages 1–3 (env, and SrcInRange over the ⟶₂ run): bf-208..243. This is the bulk, driven by 90 `.m` obligations; block 4's 55
  bindings sat at the heartbeat limit.
- the instance: bf-244..245.
- rows 578–580: bf-246..254.

## 3. Recommendation: strlcpy next
- Its arithmetic is 14 obligations against crc32's 90, so the dear stage shrinks about 6×.
- Two loads and two STORES exercise S2/S3's store case, which crc32_z never did.
- Its caps are dst and src, so envRel_cap2's shape carries. Its int argument (`size`) needs a VRel.int entry in Γ₀, a small new
  piece.
- Its green triples exist, but over the non-cap-var term. The cap-var re-proof is the first stage, as GreenCrc32Cv was for crc32
  (bf-196..203).
- Everything after the instance is crc32's TEMPLATE: X86Cv's two theorems, with the program's names and statics.
- **Price, by crc32's measured rate:** about 20–35 builds. That is a guess from §2's per-stage counts with stage 2 scaled by
  14/90, NOT a prediction. The next row pins predictions per stage, before each stage's first build, as rows 568–580 did.
- **Alternatives:**
  - unescape_one is the real-bug program, at 2× strlcpy's arithmetic and 3 stores. It is the better story and the next one
    after strlcpy.
  - sum_copy waits on the bump allocator.
  - adler32 is 2–3× crc32.

## Limits
- §1 is the term's shape only. It does not see a proof's difficulty: crc32's stage 2 cost came from heartbeats on one block, not
  from the count.
- Whether strlcpy's green triple carries to its cap-var term as cheaply as crc32's did (bf-196..203) is not known until it is
  tried.
- The census reads T's output, not the Lean side. The TL_*_cv.lean emission for strlcpy is not yet generated.
