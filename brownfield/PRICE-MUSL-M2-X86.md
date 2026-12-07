# PRICE — the agent-written musl fix M2 at x86 (STATUS-vir row 872), priced before any Lean

Written 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`. No Lean: a price, not a result. Every figure marked
MEASURED is printed by a committed tool or quoted from the file named beside it; the step estimates are ESTIMATES.

## The question
The square's packet part 1 asks for an agent-written fix. c-ares's A1 and sudo's B1 are proved through x86 at the hardened level,
with version theorems, and grounded (rows 765–771). musl's M2 is proved at L2 only: `dnM2_total` (TOTAL over T's hardened term)
and `dn_versions_m2` (packets/PACKETS.md: "All of it is at L2; M2 has no x86 statement", true when this page was written; corrected there
after RESULTS-DN-M2-X86-X12). This page prices M2's x86 statements
in the form of musl v1.1.2's own (`dn_x86j_value`, `dn_x86j_out`, closed and grounded at one instance, with the main sides).

## Measured
- **The template chain's actual cost:** musl v1.1.2 at x86 (rows 849–858) spent **32 logs**, bf-963 to bf-994, every one cited
  only by its ten RESULTS files (DN-S12, DN-X86-S3P, -S3B, -S3D, -X12, -CODE, -WIT, -WITRUN, HEADLINE-DN-GROUND, DN-X86-MAIN);
  bf-962 is the L2 stage's (RESULTS-DN-S4). Its price had said 21–46 (PRICE-MUSL-DN-X86 §3).
- **The agent-fix precedents are cheaper for a reason M2 does not share:** A1 took 10 logs (bf-681..690, RESULTS-CARES-A1-X86J-1
  to -3) and B1 9 (bf-677..680, bf-691..695, RESULTS-SUDO-B1-X86J-1 to -3), each a TOKEN PORT of its unpatched release's existing
  hardened x86 chain (row 770: "six S2B/*Bj files from p1's hardened six … token rules"). M2 is a patch of v1.1.1, and **v1.1.1
  has no x86 chain** (it is refuted, rows 841–842). Its template is v1.1.2's chain, a different term.
- **How the two terms map** (tools/dn_m2_x86_map.py, logs/dn-m2-x86-map.out): v1.1.2's hardened term has 32 blocks, M2's 28. By
  label stem, 26 pairs align; **only 1 pair (the `return` block) has equal size**; every other aligned M2 block is smaller by 42
  to 258 nodes (M2's blocks thread fewer live values: no iteration counter, no `dend`). Unaligned: v1.1.2's 6 (the clamp's
  ternary `cond.true/false/end`; the counter loop's `for.body/inc/end`), M2's 2 (the clamp's `if.then/if.end`). So the port is
  a GENERATOR RE-AIM over M2's own blocks (as the W twin re-aimed the c-ares whole's generators, rows 825–831), not a renaming.
- **Stage 3's size** (cut_planner/weighted_planner, object-MUSL/price-863-dn_m2_j.out beside price-839-dn_v2_j.out): M2 PINNED
  28 blocks, sum 1,333,980, max 216,266 (b21 while.end); v1.1.2 32 blocks, 1,482,941, the same max (b23 while.end). No block of
  M2 is heavier than v1.1.2's heaviest, which its chain proved.
- **The L2 claim S12 transfers from:** `dnM2_total` is a `TripleH`, and `TripleH P e Q := Triple P e Q ∧ (halting)`
  (Brownfield/TripleH.lean); its `.1` is the partial `Triple` that G consumes, as `DnClaim`'s was for v1.1.2. One projection, no
  new bridge theorem.

## The steps (ESTIMATES in logs; the template's actual beside each)
| step | what | logs | v1.1.2's actual |
|---|---|---|---|
| S12 | M2's typed lift (`lift_ty…`, by rfl), statics, Env, the Transfer from `dnM2_total.1`; mk_dn_s12.py re-aimed to dn_m2_j | 2–4 | 3 |
| S3 | stage 3 over M2's 28 blocks, the block lemmas generated from the term (mk_dn_s3b.py, mk_dn_s3d.py re-aimed); the clamp's `if` replaces the ternary | 3–8 | 8 |
| X1/X2 | `dnM2_x86j_value`, `dnM2_x86j_out` (G, G_mem with dest's read-back; mk_dn_x86.py re-aimed) | 2–5 | 5 |
| M C B R G | the witness at a D4-like instance: code facts, the two-region store, the source run in the kernel, the headline list regenerated and grounded (mk_dn_wit.py, mk_wit_dn_run.py, mk_wit_dn_ground.py) | 4–9 | 13 |
| main | the walk at that instance (mk_wit_dn_main.py) | 1–3 | 3 |
| **total** | | **12–29** | 32 |

**Not priced here:** a VERSION theorem at x86. A1's and B1's compare the fix with the shipped release AT x86 because both have
x86 chains and an L2 theorem relating them. M2's L2 version theorem relates it to v1.1.1 (no x86 chain); one relating M2 to
v1.1.2 does not exist at L2. It would be an L2 theorem first, priced on its own.

## Recommendation
Take it, in the order above, each stage pinned blind with a red, as rows 873–877 (P2; every build through ../saltbuild.sh at
PRIO=P1, the O111 rate). Re-price at S3, the stage the map says is a re-aim rather than a port. M2 at x86 gives the third
agent-written fix the same reach as A1 and B1; the O111 page's packet line would then read "all three agent fixes through x86".

## What would show this page wrong
- S12's Transfer needs more than `.1` (a premise of `dnM2_total` that `DnClaim` did not carry, e.g. its `Bytes` or region form).
- A generator re-aim fails on the clamp's `if` (M2 keeps v1.1.1's `if (space > 256) space = 256`, blocks `if.then`/`if.end`,
  where v1.1.2 has the conditional `space > 254 ? 254 : space`, blocks `cond.true`/`cond.false`/`cond.end`) and stage 3 needs a
  new generic rule: then S3 exceeds 8.
- The witness instance D4 is not in M2's domain (`dnBoundM2` differs from v1.1.2's bound), so the instance must be re-chosen.

## LIMITS
Labels and node counts, not proofs of equal work (dn_m2_x86_map.py's own LIMITS line); the weighted price's own LIMITS ride in
its output files; estimates are by analogy with one chain (v1.1.2's) and two token ports.
