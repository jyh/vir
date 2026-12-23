# STATUS-vir row 721: c-ares CVE-2016-5180's item 5 AT THE x86 WE PROVED — a PRICE (no Lean)

Written 2026-12-04 by the 168th vir head on local branch `brownfield-layer`, after row 705 (sudo D6's item 5 at x86,
RESULTS-SUDO-P1-ITEM5-X86). Nothing here is a prediction; each stage's PREDICTIONS file is pinned before its first Lean.

## What exists (row 709, L2 only)
c-ares is FOUR functions, two per version, and row 709 composed them BY STATEMENT (the caller's allocation of the room is not a term):
| version | size function (its L2 value) | writer (its L2 value in a tight room) |
|---|---|---|
| p1 = 1.11.0 | cares_count: `cares_count_value` (GreenCaresCountV, 269 lines) returns cntK | cares_encode: `cares_p1_value_tight` (GreenCaresP1VT, 355) |
| p2 = 1.12.0 | cares_size_fixed: `cares_size_value` (GreenCaresSizeV, 148) returns z + 2 | cares_encode_fixed: `cares_fixed_value_tight` (GreenCaresVT, 349; safety `cares_fixed_safe`) |
`cares_item5` (the two writers, one value triple at one room) and `cares_versions` (each version in its own room, off the bug, ONE
post) are the L2 item 5. No c-ares function has a cap-var term, a typed term or any S2B stage.

## T's terms under `--layer --no-default --movechk --cap-var` (tools/block_map.py, read for this price; the last block may print split)
| function | blocks | loads | stores | `.prim .not` tests | against p1 of row 705 (13 tags, 14 loads, 8 stores, 2 nots) |
|---|---|---|---|---|---|
| cares_count | 11 | 7 | 0 | 4 | smaller; no store, so no output region |
| cares_size_fixed | 4 | 1 | 0 | 1 | the smallest term in the chain so far |
| cares_encode | 33 | 23 | 6 | 6 | 2.5× the blocks; nested label/escape loops |
| cares_encode_fixed | 33 | 23 | 6 | 6 | the same shape |

## What an x86 claim can say
No x86 theorem here carries a region's contents (row 705's limit, unchanged). So item 5 at x86 for c-ares is about RETURNS:
- each size function's compiled run returns its L2 value (cntK; z + 2) as a word;
- each writer's compiled run, in an output region of length R (a layout hypothesis, as Lu is for sudo), returns the writer's value
  from the shared post;
- the version theorem at x86: for each version, its size function returns R and its writer, given a region of length R, returns
  the SAME value as the other version's, off the bug. The bytes stay L2 (row 709).

## The price, from counted logs (tools/s2b_stage_census.py at this commit, which now classifies row 705 as `p1`)
**The census was wrong for this price, and is fixed in the same commit.** p1's names contain `UnescD6`, so before the fix bf-400 was
counted as D6's 0a and bf-350 and bf-401 as D6's 0b; and bf-407 (SrcTypedUp) matched crc32's `^SrcTyped` rule and was counted in
crc32's stage 3. A `p1` rule placed before D6's, `UnescP1` in the 0b mutant rule, `Item5X86` at stage 4, and an override for bf-350
(row 704's L2 file, `extra`) fix all four. Every other row of the census is unchanged (diff of the two outputs: only those logs move);
UNCLASSIFIED falls from 62 to 53.
| program | logs (stages 0a–4; green first-build per stage; reds) |
|---|---|
| D6 (row 586) | 10: 6 proof builds, each green first; 4 reds |
| p1 (row 705) | 12: 7 green first (stage 4 holds X86 and Item5); 5 reds (+ bf-350 as `extra`) |
| m2 (row 600, +607) | 24 with the value port; stage 3 green at its third build |
| adler (row 588) | 18 |
| crc32 (row 564) | 47; stage 3 alone 30 logs (17 proof builds) before the one-block-per-declaration practice |

**c-ares at x86, item 5 included:**
- the two size functions: about 8–10 logs each (p1-sized or smaller; no stores, so stages 0b–2 are D6's ports and stage 3 is short);
- the two writers: 12–20 logs each; stage 3 is the risk (33 blocks, 6 negated tests, label loops; its in-range invariant must be read
  from the block map before any Lean, as D6's and p1's were);
- the version corollary: 2–3 logs.
**Total ≈ 42–63 logs** (3.5–5× row 705). Queue: row 705's builds waited 20–34 min each at P2, so roughly 15–35 hours of queue.

## What it would add, and the recommendation
- It adds item 5 at x86 for a SECOND real CVE, of a different SHAPE (a sizing bug: the size function under-counts by one on the bug,
  and the writer overruns the room). It is the first time the B chain carries a size function's RETURN into another function's
  region length, so the composition is new, though by hypothesis, as row 709's was.
- Confidence: high for the size functions (small, store-free), medium for the writers (stage 3 at 33 blocks).
- **Recommendation (the seat's, an internal order): take row 722 in this order:** cares_size_fixed (the smallest, to exercise the
  chain's tools on a store-free term; its cap count is read from T's CAP-VAR header at its stage 0a, not assumed here), then cares_count, then ONE writer (cares_encode_fixed, which has a safety triple), with a
  **re-price gate after its stage 3**; then the other writer and the corollary. Run at P2 as `vir` runs under the weekend pacing order
  (@127,449,975: "vir runs as usual").

**What would show this file wrong:** a log count that `python3 -I tools/s2b_stage_census.py` does not reproduce over the same logs; a
c-ares term that T refuses under `--cap-var` (block_map read all four); or an x86 theorem in Brownfield/ that carries a region's
contents.

## ADDENDUM 1 — THE RE-PRICE GATE (2026-12-04 15:16 PST, the 171st head, after cares_encode_fixed's stage 3)
**The census, fixed first.** tools/s2b_stage_census.py at 70ac014 filed every row-722 log it could name under crc32: crc32's `Cv`
caught the c-ares probes and ports (bf-412/413, 422/423, 432–434) and its `^SrcTyped` the three SrcTyped builds (bf-419, 429, 441),
so crc32 read 57 logs and a stage 0a that was only c-ares probes. Fixed in the same commit as this addendum: three programs BEFORE
crc32 (cares_sz, cares_cnt, cares_fix), the c-ares `CvMut` reds at 0b, and overrides filing row 709's L2 value files
(GreenCaresSizeV bf-383–385, GreenCaresCountV bf-389) as `extra`. Diff of the two outputs over bf-196..bf-441: only those logs
move; crc32 is back to 47 (this file's figure); no other program's row changes; UNCLASSIFIED 73 → 49 (bf-386–388, 390–391, row
709's L2 reds, stay unclassified).

**Counted (the fixed census), c-ares at x86 so far:**
| function | logs (by stage) | proof builds green at first build | reds | against this file's price |
|---|---|---|---|---|
| cares_size_fixed | 10 (0a 1 · 0b 3 · 1 1 · 2 2 · 3 1 · 4 2) | 6 of 6 stages | 4, each pinned | 8–10: at the top |
| cares_count | 10 (the same shape) | 6 of 6 | 4, each pinned | 8–10: at the top |
| cares_encode_fixed, 0a–3 | 10 (0a 1 · 0b 4 · 1 1 · 2 2 · 3 2) | 4 of 5 (0b's first build red, bf-433, unplanned) | 4 pinned + bf-433 | stage 3, "the risk", cost 2 logs: a probe (bf-440) and one proof build (bf-441) |

**The rest, re-priced:**
- cares_encode_fixed stage 4 (x86): 2 logs (X86Fv and its red), as both size functions'. The writer's total ≈ 12, the bottom of
  12–20. The value it carries is `fv_value_typed` (the z + 2 room); the no-fault half is the separate safety triple.
- cares_encode (1.11.0, the VULNERABLE writer): its block map (read at this head, the same flags) differs from cares_encode_fixed's
  in len's WIDTH only (`int` there, `size_t` here): block 14's `len++` is a CHECKED `chk addNsw 32` (stepped by SrcRW's
  `srcR_mopW`, as cares_count's were), block 16 a `cmp slt 32`, block 18 a `trunc 8 32`, and the state's len slot; every other
  line of the 33 blocks is identical. Its chain is a port of this one: ≈ 10–12 logs (its L2 value is tight only,
  `cares_p1_value_tight`).
- The version corollary at x86: 2–3 logs.
- **Total ≈ 30 done + 2 + 10–12 + 2–3 = 44–47 logs**, inside this file's 42–63, in its lower half. Queue: this head's P2 builds
  waited nothing (bf-432 … bf-441 ran 3.9–65.3 s each, header start to end); the 20–34 min of row 705's queue did not recur today.
  That is a reading of today, not a forecast.
- **Confidence:** high for all three remaining items; the other writer's one new shape (a checked add) is already handled.
- **Recommendation (the seat's, an internal order): continue in this file's order:** cares_encode_fixed stage 4 next; then
  cares_encode by ports of the Fv chain (0a–4); then the version corollary.
