# RESULTS — STATUS-vir row 790: the WALKED retro-check (the stage-3 price's joined-`letE` reading against the proved hardened chains)

Read by the 185th vir head on local branch `brownfield-layer`. **A calibration read, NOT a scored prediction:** neither reading
(PINNED, WALKED; PRICE-CARES-WHOLE-LEAN §1) was pinned before these files were built. No Lean was run.

## The instrument
- **The programs:** the 13 hardened programs proved through stage 3 are registered in `tools/cut_planner.py`'s EXTRA. Each is
  the TL file its `Brownfield/S2B/Src*j.lean` reaches by imports. Each flag set is the smallest of 64 searched that regenerates
  its TL file byte for byte, and CP1 re-checks every one (13 of 13 IDENTICAL).
- **The tool:** `tools/walked_retro.py` prices each block under both readings (`weighted_planner.price_rows`). It then reads the
  Src file as TEXT:
  - a declaration WALKS iff its text runs a stepper (never by its name: SrcKj's `k1B` walks block 1, its `k1R` only assembles
    the loop);
  - its first digits are the block tag;
  - its budget is the `set_option maxHeartbeats N in` above it.
- **Its check:** `--selftest` R1–R4, with 4 backward mutants on a symlinked mirror, each red its own arm alone.
  - The arms and the code were written together, so the red is backwards. Two refusals on the first runs were the tool's own
    rule firing on honest cases (a local stepper helper `srcR_mopA`, the program theorem `*_srcInRange`); both are excluded
    by a stated rule.
- **Unchanged:** weighted_planner `--selftest` W1–W7 (W7 now over 15 registered programs), its 7 mutants 7/7, and
  `logs/cut-planner.out` and `logs/weighted-planner.out` byte-identical.
- **Logs:** `logs/walked-retro.out` (the blocks worth a read) and `logs/walked-retro-all.out` (every block).

## 1. Against the PROOF SHAPE (all 13 programs, 211 blocks; logs/walked-retro.out SUMMARY)
| reading | AGREE | OVER | UNDER | NONE (a trip; not scored) |
|---|---|---|---|---|
| PINNED | 187 | 0 | 5 | 19 |
| WALKED | 189 | 2 | 1 | 19 |

- **PINNED's UNDERs:**
  - strlcpy b2 (a trip's cut, 26,072);
  - strlcpy b3 (197,454, proved at 400k);
  - D6 b12, p1 b9 and B1 b10 (183,833 each, proved at 400k; the same C statement in three programs).
- **WALKED's OVERs:** sum_copy b4 (217,869) and m2 b8 (224,595), each proved in ONE declaration at 200k. m2 b8 is the same tree
  as D6 b12 up to slot names (RESULTS-WEIGHTED-PLANNER WP4).
- **WALKED's UNDER:** strlcpy b2 (the trip's cut).
- **The c-ares chains:** all five hardened ones (count, A1, both writers, size; 91 blocks, 38 joined `letE`) AGREE under both
  readings. No block is flagged, and each is proved in one declaration at 200k.
- **The raised budgets were added by the hardening:** the plain SrcUv, SrcUp, SrcSv carry no `maxHeartbeats 400000`; each
  hardened port carries one.

## 2. Against MEASURED heartbeats (the hardened records' own figures; each checked to occur in its file)
| block | measured | PINNED | WALKED |
|---|---|---|---|
| D6 b12 (RESULTS-HARDENED-UJ-2: red at 200k on its first build) | 214,199 | 183,833 (−14.2%) | 224,595 (+4.9%) |
| p1 b9 (RESULTS-HARDENED-UPJ-1) | 203,091 | 183,833 (−9.5%) | 224,595 (+10.6%) |
| strlcpy b3 (s3R, a trip; RESULTS-HARDENED-LJ-1, elaboration and kernel) | 236,109 | 197,454 (−16.4%) | 238,216 (+0.9%) |
| crc32 b4 (s4 + s4b; RESULTS-HARDENED-CJ-1) | 550,877 | 1,846,134 (+235.1%) | 2,172,230 (+294.3%) |
| adler b18 (four parts, each 227–303k; RESULTS-HARDENED-AJ-1) | 908,000–1,212,000 | 893,110 (−26.3% to −1.6%) | 1,545,302 (+27.5% to +70.2%) |

## Reading
- **Near θ, with two joined `letE` in a block, WALKED is on the right side of the line and PINNED on the wrong one.** WALKED is
  +1% to +11% high; PINNED is 9–16% low, and calls three blocks that crossed 200k (one red at its first build) under. The
  exception is m2 b8: WALKED calls it over, yet it was proved at 200k, though the same tree measured 203–214k in two other
  programs.
- **With many joined `letE` (adler: 16 in a block), WALKED overprices by 28–70%; PINNED is closer.** At p ≥ 4 (crc32) both
  overprice by more than 3×, the doubling rule's known error.
- **For PRICE-CARES-WHOLE-LEAN:**
  - b46 and b51 of the hardened whole function (4 joined each) are flagged at 419–600k. That is at least twice θ under both
    readings, outside every disagreement above: they need cuts, or disclosed 400k budgets, as adler and crc32 did.
  - b13 and b14 (2 joined each: PINNED 101–114k, WALKED 183–196k) sit where WALKED ran +1% to +11% high. So their real cost is
    likely about 165–195k: at risk, not flagged, as the page says.
  - Nothing here moves the page's stage-3 row (7–15 logs).

## LIMITS
- Each hardened Src file was DERIVED from its plain one by renames, so a cut may be inherited rather than needed (strlcpy's trip
  cut is the plain's).
- A declaration may walk past its tag's block (strlcpy's s3R); the 19 NONE blocks are spent in other declarations.
- The measured figures mix elaboration-only and elaboration-plus-kernel counts (LJ-1 says both). bf-346's weights are vstepRSN's
  on plain m2; the hardened files step with StepJ/StepJS.
- Five measured blocks are not a fit: no weight is refitted here. The planner's rules are unchanged.
