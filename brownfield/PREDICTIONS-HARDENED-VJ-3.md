# PREDICTIONS — STATUS-vir row 739 V3: `cares_versions_x86j_closedV` on its MAIN side

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any Lean for it. V1 and V2 are scored (RESULTS-HARDENED-VJ-1 4/4, VJ-2 5/5). PRICE-HARDENED-VERSIONS prices V3 at 2–4 logs.
Templates: row 729's X86MainEv (the plain main side) and row 735's X86MainKj (generous fuel, the stop measured by `#eval`). The
red's site is fixed in a dated addendum after the objects exist and before the red is built.

## The objects (by tools/mk_cares_versions_main_j.py, committed with this pin)
`Brownfield/S2B/X86MainEj.lean` from X86MainEv by asserted edits: imports X86WitEj and X86MainZj; namespace Brownfield.S2BXJ with
S2BX open; the hardened programs; the walks' fuel 1000 (count) and 2000 (each writer), okRun returning at the run's first
non-step; the size's resource disjunct dropped by X86MainZj's `okZj`; three `#eval`s measuring the hardened count's and writers'
stop indices. `attempts/X86MainEjMutF.lean`: okWj at fuel 10. Dry run: 52 lines, 3,279 B; okKj, okWj, okEj at :26, :28, :30, each
`decide` at column 74; `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HM1 | X86MainEj byte-equal to the dry run (52 lines, 3,279 B). |
| HM2 | GREEN at its FIRST build: `okKj`, `okWj`, `okEj` and `cares_versions_x86j_mainV` on the three axioms; `#check @Brownfield.S2BXJ.cares_versions_x86j_mainV` prints four conjuncts, each `∃ mm ws m', S3.R3 … (.done ws, m') … ∧ VIRC.B.VRel …`, with no `∨` and no `ResWhy`; 0 `sorry`. |
| HM3 | The `#eval`s: the hardened count stops at **123** (row 735's measured stop, the same program and start state). Each hardened writer's stop minus the plain writer's 608 (row 729, bf-466) is a **positive multiple of 3** (3 word steps per executed poison statement, the per-statement cost rows 734 and 735 measured), and the two writers' differences are **EQUAL** (same blocks, same path at "a": both plain writers stop at 608). Every stop below its walk's fuel. |
| HM4 | **The red** (attempts/X86MainEjMutF.lean, audit; okWj at fuel 10): **ONE error, at okWj's `decide`**; the site in the addendum. |
| HM5 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a state on a hardened run with a reason to return RES at its layout (the walk false); a stop at or past its fuel; unequal writer
differences (the two writers would then take different paths at "a"); an axiom beyond the three; this file edited after the
objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 13:08 PST, before the red is built)
- **bf-538** (`saltbuild EXIT=0`): GREEN at the FIRST build, 0 errors in both orders, 0 `sorry`; `okKj`, `okWj`, `okEj` and
  `cares_versions_x86j_mainV` on [propext, Classical.choice, Quot.sound]; the `#check` (:48) prints four conjuncts, each `∃ mm ws
  m'` with `S3.R3 … (VIRC.WSt.done ws, m')` and `VRel`, 0 `∨`, 0 `ResWhy` (counted in the #check's own block of the log). The
  `#eval`s: **some 123** (:42), **some 647** (:43), **some 647** (:44).
- **The red** attempts/X86MainEjMutF.lean (`diff`: line 28 only, fuel 2000 → 10). **HM4's site: :28:72**, okWj's `decide`, by
  codepoint column from the MUTANT file (the green's column 74 less the two characters `10` is shorter than `2000`). No prediction
  moves.
