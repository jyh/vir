# PREDICTIONS — STATUS-vir row 762 stage 4: the AGENT-WRITTEN fix A1's version theorem (`cares_versions_a1`)

Pinned 2026-12-05 by the 181st vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any build of it. Stages 2 and 3 give A1's count's value (`cares_count_a1_value`) and its relation for every name
(`cares_rel_a1`). This stage composes them as the plain `cares_versions` (row 709 S6e) does, WITHOUT its off-bug hypothesis.

## Measured before the pin (not predictions)
- **The dry derivation** (tools/mk_cares_versions_a1.py, committed with this pin): GreenCaresVersions' theorem under 8 asserted
  replacements (the count, its value, its relation, `hoff` removed); its "a" example without the `hoff` argument; a new example at
  the BUG's witness `\.` (bC; the hypotheses' proofs are GreenCaresItem5's at bC), where the plain theorem's `hoff` is false.
  61 lines, namespace Brownfield.CVA1. tools/open_census.py over it: 0 findings.
- No measurement build: the proof is the plain composition (no stepping).

## The object (this pin)
`Brownfield/GreenCaresVersionsA1.lean` by `python3 -I tools/mk_cares_versions_a1.py`.

## Predictions
| id | prediction |
|---|---|
| AV1 | The committed file is the dry file byte for byte (`cmp`). |
| AV2 | ONE build (target `Brownfield.GreenCaresVersionsA1`) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file; both examples elaborate (so the theorem instantiates AT THE BUG's witness); `cares_versions_a1` on [propext, Classical.choice, Quot.sound]. |
| AV3 | **The red, BACKWARD** (attempts/GreenCaresVersionsA1MutR.lean, audit): line 39's `cares_rel_a1 name fn z` → `Brownfield.CR.cares_rel name fn z` (the 1.11.0 count's relation, which needs ¬ endsEscL): **ONE error, at :40:4** (`omega`: `h` is now an implication it cannot use); `cares_versions_a1` reads `sorryAx`. |
| AV4 | Budget ≤ 3 logs at P2. No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/ (`git diff --name-only --diff-filter=MDR <pin>^..HEAD`). |

## What would show this file wrong
an error in the green build; the bug-witness example failing (A1's claim would not reach the bug's input); the red at another
site or more than once; this file edited after the object exists, except an addendum.
