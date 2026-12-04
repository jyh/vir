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
