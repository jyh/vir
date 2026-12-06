# PRICE — x86 for the two agent-written fixes (STATUS-vir row 769; no Lean)

Written 2026-12-05 by the 182nd vir head on local branch `brownfield-layer` at 051b96d. A price, not a result: every log count
below is read from the named RESULTS file's own log ids; every range is an estimate, marked as one.

## What exists, and what is missing
Both agent fixes are proved at L2, plain and hardened: A1 (c-ares) in GreenCaresCountA1V, GreenCaresRelA1, GreenCaresVersionsA1,
GreenCaresA1J; B1 (sudo) in GreenUnescD6B1V, GreenUnescD6B1J. The upstream fixes they replace went on through x86 (the
compile_x86 composition: the cap-var value, the typed lift, the statics, the source side in range, x86 through G, then the
version theorem at x86, a closed witness and its main side). Neither agent fix has any x86 statement.

## The template chains, measured (logs as each RESULTS file records them)
| chain | stages (generator) | logs |
|---|---|---|
| 1.11.0 count, plain (row 722) | CV0 (cv_port.py) · CV (mk_cares_count_cv.py) · TYPED (mk_cares_count_typed.py) · STATICS (mk_cares_count_s2.py) · SRC (**hand**, block_map.py read first) · X86 (mk_cares_count_x86.py) | bf-422..431: 10 |
| p1, plain (row 705) | CV0 · CV (mk_unesc_p1_cv.py) · TYPED (mk_unesc_p1_typed.py) · STATICS (mk_unesc_p1_s2.py) · SRC (**hand**) · X86 (mk_unesc_p1_x86.py) | bf-400..411: 12 |
| 1.11.0 count, hardened (row 735) | value (KJ-0) · typed + statics (mk_cares_count_cvj_s12.py) · src (…_s3.py) · x86 (…_s4.py) · closed witness (mk_cares_count_wit_kj.py) · main side (mk_cares_count_main_kj.py) | bf-493..505: 13 |
| c-ares versions at x86, hardened (row 739) | composition (mk_cares_versions_x86j.py) · witness at "a" (mk_cares_versions_wit_j.py) · main side (mk_cares_versions_main_j.py) · headline census | bf-534..539: 6 |
| p1, hardened (row 745) | value (UPJ-0) · typed + statics + src (mk_unesc_p1_cvj_s123.py) · x86 (mk_unesc_p1_cvj_s4.py) | bf-590..598: 9 |
| sudo versions at x86, hardened (row 745) | composition (mk_unesc_item5_x86j.py) | bf-599..600: 2 |

## The port, and what is program-specific
Each agent-fix term differs from its template's in ONE line (the dispatcher body) and by one block: A1 drops 1.11.0's block 8 (the
last byte's '.' test and its read), B1 adds p2's block 5 (from[1] against 0). Rows 765, 766 and 768 ported the L2 value files by
that delta on the template's text (renames, a tag map from T's labels, the one block's lemma) and each built at its first try
(3 logs per file: probe, module, red). Per stage of the x86 chains:
- **Generated stages** (CV, TYPED, STATICS, x86, the hardened s12/s4, the witness and main-side tools): the template's generator
  run on the agent term, or the template's OUTPUT under the delta, as rows 765–768 did. Typing is checked by computation over
  the term (S2B/TypedKv.lean: `checkT_sound _ _ _ _ (by rfl)` and `rfl` controls), so it carries no block lemma; the statics
  files are of the same size and shape (StaticsUp: 8 theorems, 63 lines), read here by size only.
- **The source side in range** (plain SRC, hardened s3) is the one stage with a per-block proof: A1 drops block 8's range lemma;
  B1 needs block 5's, which p2's chain already has (D6's SrcU / s3 for the same IR block). It is the stage most likely to cost a
  second build (stage-3 cost grows with each decided guard: a seat card on the stage-3 cost model).
- **Closed witnesses** are new per program (a concrete run of the new term), by the existing witness generators.

## The price (an estimate)
| option | what | logs (estimate) |
|---|---|---|
| H (recommended) | the HARDENED chains only, both fixes, from the L2 values rows 765 and 768 already built: A1 count 5 stages (row 735's KJ-1..5) + A1 versions at x86 (row 739's 3 + the census); B1 2 stages (row 745's s123, s4) + B1 versions at x86 (1) | 18–30 |
| P | the PLAIN chains only, both fixes: A1 (6 stages from row 722) + B1 (6 from row 705) + the two version compositions | 20–30 |
| H + P | both | 38–60 |

**Recommendation: H.** The hardened chain is the stronger statement (every plain claim is its hardened twin without `hbyte`, and
the hardened x86 headlines are the census row 739 V4 counts), its generators are the newest and were themselves built by
alignment, and the L2 ports it starts from exist (rows 765, 768). Take B1 first (2 stages and its composition; the source
side's block 5 already proved for p2), then A1 (5 stages and 3 composition files; dropping a block is cheaper than adding one,
but its chain is longer). Priority stays P2,
behind any O95 act.

## Limits
- Estimates scale the template chains' measured logs by the share of stages that are generated; none is measured on an agent
  term yet. The first stage of each chain (its x86 statics) is the place to re-price.
- Not read here: whether the x86 headline census tools (row 739 V4, mk_headlines_x86j.py) need a new row per agent fix.
