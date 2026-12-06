# PLAN-CARES-WHOLE-X86-S3 — STATUS-vir row 801, stage 3: SrcInRange for the whole of c-ares `ares_create_query`, read from T's term before any Lean

Written 2026-12-06 by the 190th vir head on local branch `brownfield-layer`. **No Lean was run for this page.** It is the
block map that every first-build-green stage 3 read first (block_map.py's own docstring: row 586 green at its first build
with the map read; row 585 without it took 6 runs). The figures in §4 are ESTIMATES.

## 1. The instruments
- **tools/block_map.py** now takes T's five later flags (`--poison-join --movechk-formed --heap-cap --out-tag --gep-chain`),
  passed to `translate` under T's own names. An absent flag is T's default. The old invocation on the 1.12.0 writer is
  byte-identical before and after the edit (`cmp` 0).
  - `logs/block-map-cares-whole-j.out` is the whole's hardened term under T's accepting flags (cut_planner.EXTRA's
    `cares_whole_j`).
  - It reads 56 blocks: `SUMMARY blocks=56 loads=33 stores=37 m=140 not_conditions=13`. The 56 agree with
    GreenCaresWholeJ's `splitN 110` (55 tested blocks and a default).
- **tools/block_map_summary.py** (new) gives each block's loads and stores with their offset expressions, its conditions, its
  joined `letE … := ite`, and each jump with ONLY the slots it changes. Output: `logs/block-map-cares-whole-j.summary.out`.
  - `--selftest` has 2 arms. Its backward mutant, which nests on parentheses only (this head's first draft), splits
    `add[x.16, (1,)]` and reds S1.
- **tools/cares_whole_s2a.py** (row 792, unchanged) shows that the writer's b0..b29 are the whole's b15..b44 up to the slot map
  (same-named slots, the writer's q0 → `call`): 26 of 30 are EQUAL, and 4 DIFF.

## 2. The blocks, in four classes (slots: x.12 len, x.14 w6, x.15 w6137, x.16 q, x.17 name.addr, x.18 p; the four caps x.19–x.22)
| class | blocks | what moves | offsets touched |
|---|---|---|---|
| A. entry and strlen | b0–b5 | b0 zeroes *bufp and *buflenp (offset 0); b1–b3 the strlen loop (len := len + 1); b4 sizes the buffer (two SELECTS, `letE … := ite`); b5 the ENOMEM exit (retval 15) | name at `x.17 + toIntS len` (b1); the two out-cells at 0 |
| B. header | b6–b14 | b6 sets q := 0, w6 := 0; b7–b9 zero the 12 header bytes (w6 < 12); b10–b14 the id, flags and count bytes | heap at `x.16 + toIntS w6` and at x.16 + 0..2, x.16 + 4 + 0..1, x.16 + 10 + 0..1 |
| C. the writer, ported | b15–b44 (writer b0–b29) | the writer's loops at the slot map. b15 is a DIFF only at the writer's entry. b18 adds `q := q + 12` (HFIXEDSZ). b21 and b32 exit to 55 with retval 8 where the writer went to 47 | as the writer's SrcFj (S2B/SrcFj.lean, 468 lines, 33 blocks), q shifted by 12 |
| D. question, OPT, return | b45–b55 | b46 the root label and the question's type and class (q := q + 1 + 4), and is FLAGGED; b47–b50 the OPT zero loop (w6137); b51 the OPT record (q := q + 1 + 10), FLAGGED; b52 buflen := q − base (`sub.ptr.sub`) and two SELECTS; b53 EBADNAME; b54 *buflenp and *bufp; b55 `ret retval` | heap at x.16 + 0..4 (b46), `x.16 + toIntS w6137` (b49), x.16 + 0..10 (b51); the out-cells at 0 (b54) |

## 3. What stage 3 must carry, and what it may reuse
- **The bound.** Every Int offset is name's (x.17, x.18 ∈ [0, Ln]) or the heap's (x.16). The heap's offset is 0 through the
  header, then 12 plus the writer's t. The writer's relational invariant is t ≤ p + 1 with p ≤ Ln; row 792's port wrote it
  `t ≤ p + 1 + K`, K = 12. At b45 it is at most Ln + 13, after b46 at most Ln + 18, after b51 at most Ln + 29. So `Ln ≤ 2^60`
  bounds every offset, as it does for the writer. The two w64 counters (len, w6, w6137) enter offsets only through `toIntS 64`,
  which is in range by type.
- **The selects (b4, b52).** These are `letE … := ite c (ret a₁) (ret a₂)`, the census's 4 sites. Stage 3 has `srcR_letE` and
  `srcR_iteB` (S2B/SrcRJ, SrcRS). What is missing is a HEAD lemma: a run of `ite c (ret a₁) (ret a₂)` returns a₁ or a₂ on an
  unchanged store. That is `pj_head_ret`'s twin (S2B/SrcRJ.lean:47), generic and small, as PRICE-CARES-WHOLE-X86 §1 read.
  Whether `vrunRSNJ` reaches it as a stepper arm (like `srcR_pj`) or needs a hand step is UNREAD.
- **The flagged blocks.** b46 and b51 are over θ under both readings (PRICE-CARES-WHOLE-LEAN §1). Each is a run of byte stores
  through q with joined probes. Cut each into at least 3 declarations where the tail reads only the state (a seat
  card), and price the cuts with tools/weighted_planner.py before the pin. b10, b13, b14 and b40 are "at risk"
  (150,000 to θ under WALKED).
- **What is NOT redone.** The transfer to the typed instance needs `Fragment.ok` of both terms and the erasure link. S12
  proved all three without evaluating the body (`wj_frag_typed`, `wj_frag_eWj'`, `wj_lowerT_link`). So stage 3 ends at
  `srcInRange_transfer`, as SrcTypedFj does.
- **The size lesson (RESULTS-CARES-WHOLE-X86-S12).** Any goal that needs the whole body is the kernel's (`decide +kernel` on a
  closed term) or goes through a peel or erasure lemma. It never goes to an elaborator `rfl`. Per-block stepping is
  per-block: the L2 value chain (GreenCaresWholeJ*, the same 56 blocks) already stepped every block at this size.

## 4. The order and the price (ESTIMATES)
| step | what | logs |
|---|---|---|
| S3a | the select head lemma and its stepper arm, red-first (a select whose head claims a third value) | 1–2 |
| S3b | class C by PORT: SrcFj's 30 block lemmas re-aimed by the slot map and the tag offset +15, with q shifted by K = 12, generated as mk_cares_whole_s2.py ported V1; the 4 DIFF blocks by hand | 2–4 |
| S3c | classes A, B and D (26 blocks), b46 and b51 cut; the frame `SRW` over 24 slots | 2–5 |
| S3d | the top theorem over every store with `Ln ≤ 2^60`, from the entry through `eWj'_eq`, and the typed transfer | 1–2 |
| | total | 6–13 (PRICE-CARES-WHOLE-X86 §4: 7–15) |

## What would show this plan wrong
- A block whose offset is not bounded by name's length and the constants above. Then the invariant is wrong. The writer's
  SrcFj carries exactly this relation, so the first place to look is the port.
- A select that the stepper cannot reach as an arm. Then S3a grows to a hand step per site (4 sites).
- Per-block cost beyond the planner's weights. The weights are vstepRSN's on plain m2, and this program has no Src file yet
  (PRICE-CARES-WHOLE-LEAN §1's limits).
