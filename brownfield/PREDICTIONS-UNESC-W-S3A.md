# PREDICTIONS-UNESC-W-S3A — STATUS-vir row 823 S3a: the W twin's tag-independent outer-loop block lemmas, ported from D6 (pinned before its build)

Written 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, after S2 (RESULTS-UNESC-W-S2, 4/4: the inner loop by
D6's own tactic text). **Pinned BEFORE any build of these objects.** **Every result names the helm's condition (@130,049,419):
under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the
program is not byte-for-byte sudo's caller.**

## Scope
S3 is the outer loop and the entry (PRICE-UNESC-W-0B: 4–10 logs). **S3a** is its mechanical part: D6's GreenUnescD6CvJV2 lemmas
for the blocks S2a measured EQUAL and that read no string, so they hold at ANY tag of from (after the last argument the tag is 0):
d18F, d18T (W b28, the return), d11V, d14V (W b21, b24, `return NULL`), nullV (the NULL lemma) and d17V (W b27, `*--to = '\0'`,
then the return). D6's d13V (while.end → `*to++ = ' '` → for.inc) is NOT ported: it crosses W's `for.inc52`, one of S2a's two DIFF
blocks (W steps av, not k and from). It, d1V (the outer induction over the tags) and d0V (the entry, with W's 11 new blocks)
are **S3b**, by hand.

## The objects
- `tools/mk_unesc_w_s3a.py` (new): the source's section from `variable` to the outer loop, less d13V, under replacements each
  refused unless at its stated count: `TVdv fr ua Lf Lu ff` (7) → `TVwg …`, W's TWv with the tag a parameter `tg` after av;
  `N sz kk sa ka` with N a numeral (5) → `N+10 sa d7 av tg`; the binders (6) → `(sa d7 : BitVec 64) (av tg : Int)`; the other 4
  → `sa d7 av tg` (four for four, so every positional `_` count is kept); `goUj N` (3) → `goWv N+10`; `goRUj` (2), `jUj` (4),
  `FatUj_subst` (6), `vrunVJ` (6) → W's; `unfold TVdv` (5) → `unfold TVwg TWv`; `unfold dRet` (2) → `unfold dRetWv`; the names
  → w28F, w28T, w21V, w24V, nullW, w27V; ua → call, Lu → Lc; `dRet` leaves the SD open. Refused if any D6 token survives.
- `Brownfield/GreenUnescWJV2a.lean` (generated, 5,436 B): `TVwg` and the six lemmas, 6 `#print axioms` lines.
- `Brownfield/GreenUnescWJV2aRed.lean` (generated): `w28T_vF`, the clear flag's return claimed NULL.
- `open_census.py`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US3A-1 | Both generated files equal a fresh regeneration (`cmp` 0), at the pin and at scoring. |
| US3A-2 | bf-893, `PRIO=P1 ./logged-build.sh bf-893 Brownfield.GreenUnescWJV2a`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 6 axiom lines within {propext, Classical.choice, Quot.sound}. |
| US3A-3 | bf-894, `PRIO=P1 ./logged-build.sh bf-894 Brownfield.GreenUnescWJV2aRed`: `saltbuild EXIT≠0`; exactly 1 error in both orders, at line 22 (`exact ret_rule'`). |
| US3A-4 | 2 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- w27V red: W's block 27 is not D6's b17 up to the map (S2a scored it EQUAL), or its movechk probe on `to` moved.
- w28F/w28T red: W's default is not D6's `dRet` up to the map (W's is the nullable return on the flag; D6's the same).
