# RESULTS-MUSL-ITEM5-P5B — STATUS-vir row 860, P5b: in packet part 5's domain, v1.1.1's spec at v1.1.2's bound IS v1.1.2's spec, scored

Scored 2026-12-07 by the 226th vir head on local branch `brownfield-layer`, against PREDICTIONS-MUSL-ITEM5-P5B pinned at
**3b1cfc37** before any build. **8 of 8 HOLD.**

Two logs, both P1, one chain on an idle queue (03:26:50–03:27:06 PST, from each log's own start and end stamps by `date`):

| log | target | `saltbuild EXIT` | sha256/16 | lines |
|---|---|---|---|---|
| bf-1011 | `Brownfield.DnRel1` | 0 | b09302225d3396de | 14 |
| bf-1012 | audit `attempts/DnRel1Red.lean` | 1 | 25fb2c9e12a5643f | 129 |

## What is now proved
`Brownfield/DnRel1.lean` proves, for EVERY message, end, src and space (no census case, no B1):
- **`dnSpec1_dom`:** `dnDom1 msg en src space → dnSpec1 msg en src space (dnBound en) = some (dnSpec msg en src space)`.
  In packet part 5's domain, musl v1.1.1 run to v1.1.2's iteration bound returns exactly what v1.1.2's spec returns,
  and writes exactly the same cells. `dnOut1_dom` states it for the whole observable outcome.
- **`walk1_mono`, `dnSpec1_mono`:** a v1.1.1 walk that has ended keeps its result at any larger fuel.
- **`dnSpec1_dom_ge`, `dnSpec1_dom_unique`:** in the domain, v1.1.1 at any fuel from the bound on, and whatever v1.1.1
  returns at any fuel at all, is `dnSpec`. P5d rewrites with `dnSpec1_dom_unique` once P5c gives v1.1.1's term a fuel at
  which it ends.
- The core is `walk1_eq_walk`: for room ≤ cap, a `walk1` that ends within `n` and copies only labels that fit `room` is
  `walk` at `n`. It is an induction on the fuel with the two walks in step.

P5a's 591 in-domain C3 examples are now closed instances of a theorem, not only `decide` facts.

**The price's invariant was not needed (P5B-6).** PRICE-MUSL-ITEM5 (a) and RESULTS-P5A's "Next" planned the induction with
the invariant |out| ≤ min(space, 254). The proof uses only room ≤ cap, |out| ≥ 0, and the two domain clauses:
- where v1.1.1 refuses (`b + 1 > cap`), room − |out| ≤ room ≤ cap < b + 1, so v1.1.2 refuses;
- where it copies, the COPY clause gives |out| + b + 1 ≤ room, so v1.1.2 copies.
Those two pinned records stay as written; this file is the correction.

The controls went red at exactly the step each removed (read from the omega counterexamples in bf-1012):
- **M1** (no room ≤ cap) fails only where v1.1.1 refuses at cap and v1.1.2 copies. Its constraints: b ≥ cap,
  b + 1 ≤ room − |out|, room unbounded against cap.
- **M2** (the COPY clause against cap) fails only where v1.1.1 copies and v1.1.2 refuses. Its constraints:
  |out| + b + 1 ≤ cap, b + 1 > room − |out|, room ≤ cap.
- **M3** (the fuel order reversed) fails at fuel 0, at the `n ≤ k` step, and at each of the 4 recursion goals.
- **R1** decides the domain false at D1 (census T1, OVERFLOW).

LIMITS:
- The relation is between the two SPECS (`walk1`, `walk`), not the terms. P5c ties v1.1.1's hardened term to `walk1`;
  P5d composes P5c, P5b and `dn_total`.
- The witnesses W1–W4 sit at D2 only.
- `mk_dnrel1_red.py --sites` printed the `exact` token's column (11) for M3's line-74 site. Lean places that error at the
  argument `hk` (column 31). The pin named that site's line and needle, not its column. The other five sites' printed
  columns are Lean's, less one (Lean's columns are 0-based).

## Scores
| id | verdict | evidence |
|---|---|---|
| P5B-1 | HOLD | bf-1011: `saltbuild EXIT=0`; `ℹ [73/73] Built Brownfield.DnRel1 (1.7s)`; 0 errors by the union of both orders and 0 lines with `error`; 0 lines with `sorry` (case ignored); 0 `warning` lines; 0 home paths. Green at the first build. |
| P5B-2 | HOLD | Exactly 8 lines carry the prefix `Brownfield/DnRel1.lean:` and `axioms`, at lines 133–140. Each reads `depends on axioms: [propext, Quot.sound]`; 0 `sorryAx`. No theorem uses Classical.choice. |
| P5B-3 | HOLD (vacuous) | P5B-1 held, so there was no failure to place. |
| P5B-4 | HOLD | bf-1012: `saltbuild EXIT=1`, 0 abort/deep-recursion/stack lines. Exactly 11 errors by the union of both orders and by plain `grep -c error` (11). They sit at 30:8 ×2, 52:8 ×2, 67:14, 69:28, 74:31 ×4 and 79:26. Needles: `omega could not prove the goal` 6 (the six at lines 30, 52, 67, 69); `mismatch` (case ignored) 4, each ``Application type mismatch: The argument hk``; ``Tactic `decide` proved that the proposition`` 1, reading `dnDom1 msgD1 endD1 srcD1 spaceD1` … `is false`. |
| P5B-5 | HOLD | No other site: the six sites above account for all 11 errors. |
| P5B-6 | HOLD | The 8 theorem statements, extracted from `theorem` to `:=`, have 0 lines with `length` and 0 with `≤ src`, `src ≤` or `0 ≤`. Positive controls: the same needles read 1 and 1 on PREDICTIONS-MUSL-ITEM5-P5B.md, and `walk1_eq_walk`'s three hypothesis lines (`hrc : room ≤ cap`, `isSome = true`, `fits1 msg en cap room`) read 3. P5B-1 proves them sufficient. |
| P5B-7 | HOLD | 2 logs (bf-1011, bf-1012), within the price's 1–3 builds. DnRel1.lean is 140 lines by wc, within 80–150. |
| P5B-8 | HOLD | `git diff --name-only --diff-filter=MDR 3b1cfc37^..HEAD` lists nothing (4 files added), measured before this file's commit. `tools/mk_dnrel1_red.py --check` reads `cmp 0`. |

## Next
P5c: v1.1.1's value, total, on its own hypotheses (it ends within some n, and it copies nothing past space), over T's hardened
v1.1.1 term. Priced in PRICE-MUSL-ITEM5 (a). Then P5d, `dn_item5`: P5c + `dnSpec1_dom_unique` + `dn_total`, by rewriting.
Then P5e, each clause necessary.

**ADDENDUM (2026-12-07, the 228th head): P5d did not use `dnSpec1_dom_unique` or any rewrite.** P5c's claim takes the fuel and
the result as arguments, so `dnSpec1_dom` meets it directly (RESULTS-MUSL-ITEM5-P5D, its FINDING; the sentences above at lines
20 and 63 are superseded there). `dnSpec1_dom_unique` stays proved.
