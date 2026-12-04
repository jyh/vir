# STATUS-vir row 705: the fix packet's item 5 for sudo CVE-2021-3156 (D6) at the x86 we proved: a PRICE (no Lean)

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`, after row 704 (RESULTS-SUDO-ITEM5-LEAN, cf98012).

## What exists, and what the x86 claim can say
- p2's D6 x86 theorem (`S2BX.unesc_x86`, row 586, RESULTS-SUDO-D6-X86) carries the RETURNED VALUE, `valOf (vOfP S D)`, as two
  words through `VRel.pair`. It does not carry user_args's bytes. No x86 theorem here carries a region's contents.
- So item 5 at x86 can say: on the domain, the compiled runs of p1 and p2 both return `valOf vT` (user_args itself). The p2 half is a
  corollary of `unesc_x86` under `hSD` (vOfP's `if_pos`), with no new build beyond the final file.
- The p1 half needs p1 through the whole B chain: T `--cap-var` for p1 (no `TL_unesc_packed_mcv` exists for p1), then stages 0a, 0b
  (the CV port of GreenUnescD6P1V, by cv_port.py), 1 (typed), 2 (statics, env, transfer), 3 (SrcInRange) and 4 (one application
  of G, row 583).

## The price, from counted logs (tools/s2b_stage_census.py over bf-196..352; its D6 row, as printed, also counts bf-350, row 704's L2
## file, under 0b by its name; that is a label, not a D6 run)
| program | stages 0a–4: proof builds (first-build green) | reds | logs |
|---|---|---|---|
| D6 (p2, row 586) | 1 + 1 + 1 + 1 + 1 + 1 = 6, all green first (the census's second 0b proof is bf-350, excluded) | 4 | 10 (bf-271..280) |
| m2 (row 600) | 1 + 1 + 1 + 1 + 3 + 1 = 8, stage 3 green at its third | 5 + 1 probe | 14 |
| m2's value at x86 (row 607) | V-L2 2, V-0b 1, V-2 1, V-4 1 = 5 | 5 | 10 |

**p1 at x86, item 5 included: 13–17 logs.** That is D6's template plus the final corollary (1–2 logs), with m2's stage-3 spread as
the upper end. The L2 proof is already green (row 704), so 0b is a port, not a proof. **Wall time today:** bf-350 waited 61 min in
the P2 queue, behind a P1 job; bf-351 waited 20 s and bf-352 about 8 min. At 13–17 builds that is roughly 3 to 17 hours of queue
alone. Seat time is about 0.3–0.6 seat-days at row 586's pace (10 runs).

## What it would add, and the recommendation
- It adds item 5 at the x86 we proved for ONE function. Every stage repeats a template that went green first time for D6.
  Confidence is high, and the new knowledge is low.
- Row 706 (a SECOND real CVE, no Lean, the survey first) adds a new object. Its stage 3, pinned before any Lean, is row 614's
  re-read condition (a fresh validation set for the declaration planner).
- **Recommendation (the seat's, an internal order): take 706 first, and 705 after it.** 705 stays QUEUED at this price. If 706's
  program crosses the x86 edge, its packet's item 5 can be priced at x86 against this one.

**What would show this file wrong:** a log count that `python3 -I tools/s2b_stage_census.py` does not reproduce over the same logs,
or an x86 theorem in Brownfield/ that carries a region's contents.
