# PREDICTIONS — STATUS-vir row 762 stage 3: the relation for the AGENT-WRITTEN fix A1 (`cares_rel_a1`)

Pinned 2026-12-05 by the 181st vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any build of it. DESIGN-CARES-AGENT-FIX chose A1 (`if (*name && *(p - 1) != '.')` → `if (*name)`); its census (logs/cand761-
cares-fix.out) found A1 safe and exact on the bug's names, one byte spare on names ending in a real '.'. This stage is the spec half
of that claim for EVERY name: |(enc s).1| ≤ cntA1, with no bug clause (the 1.11.0 count's `cares_rel` needs `¬ endsEscL`).

## The object (this pin)
`Brownfield/GreenCaresRelA1.lean` (110 lines, namespace Brownfield.CRA1), adapted BY HAND from GreenCaresRel's `rel_main`,
`enc_le`, `cntK_eq` (row 709 S6d): `tl` → `tlA` (1 unless the list is empty), the off-bug hypothesis removed (its one use derived
`tl = 1` in the last-label case; `tlA = 1` holds for any non-empty list), `lastB` no longer needed in the bridge. Declarations:
`tlA`, `cntA1L`, `cntA1`, `relA1_main`, `enc_le_a1`, `cntA1_eq`, `cares_rel_a1`, two controls (`\.`: A1's count = the writer's
3 bytes where the 1.11.0 count gives 2; "a.": the writer needs 3, A1 gives 4). tools/open_census.py over the dry file: 0 findings.

## Predictions
| id | prediction |
|---|---|
| AR1 | The committed file is the dry file byte for byte (`cmp`). |
| AR2 | ONE build (target `Brownfield.GreenCaresRelA1`) GREEN at the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file; the two controls elaborate; `relA1_main`, `enc_le_a1`, `cares_rel_a1` on [propext, Classical.choice, Quot.sound] and `cntA1_eq` on [propext, Quot.sound] (their plain twins' lines, bf-656). |
| AR3 | **The red, BACKWARD** (attempts/GreenCaresRelA1MutB.lean, audit): line 18 `tlA` restored to the 1.11.0 count's test (`if s ≠ [] ∧ lastB s ≠ some 46 then 1 else 0`): errors at EXACTLY lines **39** (`ht`), **65** (`ht'`), **82** (cntA1_eq's `0 < z` bullet), **99** and **103** (both controls), one per line, 5 in all (columns read at the build); `relA1_main`, `enc_le_a1`, `cntA1_eq`, `cares_rel_a1` read `sorryAx`. So every step that uses A1's byte goes red when the old test returns. |
| AR4 | Budget ≤ 3 logs at P2 (the green, the red, one spare). No file that existed before this pin is modified under `'*.lean'` or brownfield/tools/ (`git diff --name-only --diff-filter=MDR <pin>^..HEAD`). |

## What would show this file wrong
an error in the green build (the adaptation does not hold without the off-bug hypothesis); a red at a line not listed, or a listed
line silent; an axiom beyond the three; this file edited after the object exists, except an addendum.
