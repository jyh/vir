# PREDICTIONS — STATUS-vir row 739 V2: the CLOSED witness of `cares_versions_x86j` at the name "a"

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree and before
any Lean for it. V1 is scored (RESULTS-HARDENED-VJ-1, 4/4). PRICE-HARDENED-VERSIONS prices V2 at 2–5 logs. Template: row 727's
witness (PREDICTIONS-CARES-VERSIONS-X86-WIT; VW1–VW5, green at its second build, its red 10 errors). The red's sites are fixed in a
dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- tools/mk_cares_versions_wit_j.py (committed with this pin) derives the witness from row 727's template by asserted edits and
  fills its arguments from `cares_versions_x86j`'s own binders: 101 explicit arguments (row 727's 100 and `hbyteZ`); NZ → NJ 18
  times; each program's two names 12 and 14 times; 498 lines, 22,721 B.
- **A finding the census made before the pin, and the edit it forced:** the first dry run declared the template's names in
  `Brownfield.S2BX`, and `tools/open_census.py --dry` reported **87 REDECLARED** (every one against X86WitEv: q1W, LQ, roomK, σW,
  layW, CKx, cK, …), so any module importing both witnesses would fail. The tool now declares them in `Brownfield.S2BXJ` (free in
  the tree) and opens `Brownfield.S2BX` for what it applies; re-run: **0 findings**.

## The objects
`Brownfield/S2B/X86WitEj.lean` and `attempts/X86WitEjMutR.lean` (`def LQ : Nat := 3` → 2, row 727's red) by that tool. Reused by
import: X86WitZj (the hardened size's code facts and finishing run, `hbyteZ`) and through it X86WitZv's store σZ, layZ, cpuZ and
source facts. Computed here as row 727 computed the plain ones: the hardened count's and both hardened writers' code facts and
finishing runs, at their own fuel `NJ := 4000` (run₂ stops at the first configuration that cannot step).

## Predictions
| id | prediction |
|---|---|
| HD1 | X86WitEj byte-equal to the dry run (498 lines, 22,721 B). |
| HD2 | GREEN at its FIRST build: `layW_ok`, `driverCall_w` and `cares_versions_x86j_closedV` each on [propext, Classical.choice, Quot.sound]; `#check @Brownfield.S2BXJ.cares_versions_x86j_closedV` prints a proposition with NO hypothesis, the conjunction of the four functions' conclusions; 0 `sorry`. |
| HD3 | The three runs computed here close by `rfl` at NJ (`rK_eq`, `rW_eq`, `rE_eq`), the size's by X86WitZj's `rZj_eq`; the hardened writers' code facts close by the template's own tactics (`decide`, `decide +kernel`): the price's named risk (a count-then-bound split) does NOT occur. |
| HD4 | **The red** (attempts/X86WitEjMutR.lean, audit; LQ := 2): **10 errors**, row 727's measured shape: `roomK`'s and `roomE`'s `decide` (one each), and four false `rfl`s with two errors each (`rW_eq`, `rE_eq`, `evW`, `evE`: with a two-byte output region both writers' runs stop short of a return). Every site in the addendum. |
| HD5 | Budget ≤ 5 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a hardened run that does not return within NJ (the fuel guess, not a measurement, would be the cause, and is named here); a code
fact that needs a different tactic; an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's sites (2026-12-05 13:04 PST, before the red is built; first committed as "13:07", a time I typed before the clock was read, corrected in the next commit)
- **bf-536** (`saltbuild EXIT=0`): GREEN at the FIRST build (111 s), 0 errors in both orders, 0 `sorry`; `layW_ok`, `driverCall_w`
  and `cares_versions_x86j_closedV` on [propext, Classical.choice, Quot.sound]; its `#check` (:495) opens with the conclusion,
  `((∃ mm, (∃ ws m', S3.R3 Brownfield.S2BXJ.CKx …`, no hypothesis before it.
- **The red** attempts/X86WitEjMutR.lean (the tool's `--mutant`, LQ := 2). HD4's 10 sites, each row 727's bf-463 site at the
  hardened declaration's own line (the tool prints the lines and columns; `grep -n` agrees): `roomK` **:38:42**, `roomE`
  **:39:47** (`decide`); `rW_eq` **:446:0 and :446:58**, `rE_eq` **:449:0 and :449:58**, `evW` **:469:0 and :469:40**, `evE`
  **:472:0 and :472:40** (not-defeq at the declaration, type mismatch at its `rfl`). No prediction moves.
