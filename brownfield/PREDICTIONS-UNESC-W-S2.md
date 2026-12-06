# PREDICTIONS-UNESC-W-S2 — STATUS-vir row 823 S2: the INNER copy loop of sudo 1.9.5p2's set_cmnd W twin, ported from D6's value proof once per tag (pinned before its build)

Written 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, after S1 (RESULTS-UNESC-W-S1, 7/7; S1B, 4/4).
**Pinned BEFORE any build of these objects.** PRICE-UNESC-W-0B priced S2 at 4–10 logs (its ADDENDUM 1: the low end, S2a's 16 of
18 blocks EQUAL). **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS
(0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## The scope of this pin
S2 is D6's INNER loop: `GreenUnescD6CvJV1.lean`'s `H11dv`, `d9V`, `d10V` and `d3V` (D6 b3–b12, the unescape of one argument with
the room check), which S2a measured EQUAL to W b13–b22 up to the slot map and the tag dispatch. D6's OUTER loop and entry
(GreenUnescD6CvJV2's d1V, d11V–d18, d0V) cross S2a's two DIFF blocks (`for.cond`, `for.inc`) and W's 11 new blocks: S3.

## The objects
- `tools/mk_unesc_w_s2.py` (new): the source's declarations from `def TVdv` to its section's `end`, ONCE PER TAG j (1: from reads
  s1, region 3; 2: from reads s2, region 4), under replacements each refused unless found at its stated count: the triple
  (`TVdv …` → `TVw<j> …`, W's `TWv` with from's tag fixed at j; 10 uses); the slots (S2a's map: `hU N sz kk sa ka` → `hU N+10 sa d7
  av`, 10; the binders, 4; the other 5 arguments); the dispatcher (`goUj N` → `goWv N+10`, 9; `jUj` → `jWv`, 10; `FatUj_subst`,
  9; `vrunVJ` → `vrunVW4`, 9; `unfold TVdv` → `unfold TVw<j> TWv`, 3); the names (d9V/d10V/d3V/H11dv → w19V/w20V/w13V/H21w + j);
  the regions, token-bounded (fr → s<j>, ff → f<j>, Lf → L<j>, ua → call, Lu → Lc). Refused if any D6 token survives. **The
  tactic text is D6's own; no tactic is typed.** (A stated count was wrong at the first dry run, 7 for 5; the tool refused and
  the count was corrected by arithmetic: 21 = 2 + 10 + 4 + 5.)
- `Brownfield/GreenUnescWJV1.lean` (generated, 21,628 B): `TVw1`, `H21w1`, `w19V1`, `w20V1`, `w13V1` and the same for tag 2;
  4 `#print axioms` lines (w20V and w13V per tag). `w13V<j>`: the inner loop at block 13 with D6's value invariant, by strong
  induction on z − o; block 21 (NULL at t = D) stays a hypothesis (`H21w<j>`), as D6 left it.
- `Brownfield/GreenUnescWJV1Red.lean` (generated): w19V1 as `_L2` (its range premise `o < L1` → `o < L2`: from's probe reads s1, so
  the stepper's range obligation must fail) and `_J` (StepJ's `vrunVJ`: no dispatch rule).
- `open_census.py` over both: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US2-1 | Both generated files equal a fresh regeneration (`cmp` 0), at the pin and at scoring. |
| US2-2 | bf-891, `PRIO=P1 ./logged-build.sh bf-891 Brownfield.GreenUnescWJV1`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 4 axiom lines within {propext, Classical.choice, Quot.sound}. **D6's inner-loop proof text goes through on W for both tags unchanged except by the map.** |
| US2-3 | bf-892, `PRIO=P1 ./logged-build.sh bf-892 Brownfield.GreenUnescWJV1Red`: `saltbuild EXIT≠0`; exactly 2 errors in both orders, one at each `exact jWv` line, 24 (`w19V1_L2`) and 30 (`w19V1_J`). |
| US2-4 | 2 logs, at the bottom of S2's priced 4–10 for the inner loop. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- US2-2 FALSE at a byte fact: the dispatch's read address is not in the form D6's `hbo`/`hbo0`/`hbo1` state (the poison join's
  `vomega` cannot see the byte bound). Then the port adds the missing form, generated, and the pin's addendum names it.
- US2-2 FALSE at a tuple position: D6's tactic text names a state position that moved under the map (the price page's third risk).
- US2-2 FALSE in one tag only: the region-4 read (dispLd4) and region-3 read differ in a way the smoke lemmas did not exercise.
