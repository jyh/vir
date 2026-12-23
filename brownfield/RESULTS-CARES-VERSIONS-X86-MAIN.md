# RESULTS — STATUS-vir row 729: `cares_versions_x86` on its MAIN side (PREDICTIONS-CARES-VERSIONS-X86-MAIN, pinned 398855e)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the price input bf-466 (the probe, c9571d0); the pin
(398855e); both objects and the red written, ADDENDUM 1 fixing the red's site, committed before any build (6d4d1ec); bf-467 (red,
unplanned); the fix, the red regenerated, ADDENDUM 2, committed before the next build (6847a1a); bf-468; bf-469.

**At the name "a", all four compiled c-ares functions of the CVE-2016-5180 version theorem land on their MAIN side**: the 1.11.0
count and its writer in its room, the 1.12.0 size function and its writer in its room each have an x86 run R3-related to a word
run that ends `done`, with words VRel-related to the function's L2 value. `S2BX.cares_versions_x86_mainV` has no hypothesis and
no disjunct; its statement is INFERRED from row 727's closed witness through `left_of_noRes`, never typed. The resource side is
refuted per run by one LINEAR walk (`okRun`): count 108 steps, each writer 608, each checked in the kernel in seconds.

| id | measured | verdict |
|---|---|---|
| MV1 | bf-467: WRunOk GREEN at its first build; `okRun_sound` and `left_of_noRes` on [propext, Quot.sound]. | **HOLDS** |
| MV2 | bf-467 and bf-468: `okK` (fuel 109), `okW` (609), `okE` (609) GREEN by `decide +kernel`, each on the three axioms; the whole file elaborates in 3.6–3.8 s. No reached state of any run has a reason to return RES at its layout (layZ for the count, layW for both writers). | **HOLDS** |
| MV3 | bf-468: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `#check @cares_versions_x86_mainV` (:43) prints `((∃ mm ws m', S3.R3 CKx PKx layZ (.done ws, m') … ∧ VIRC.B.VRel …) ∧ ∃ mm ws m', …) ∧ …`: four main sides, **0 `∨` and 0 `ResWhy`** in the printed statement (counted), no hypothesis; on [propext, Classical.choice, Quot.sound]. | **HOLDS** (green at the SECOND build; see bf-467) |
| MV4 | bf-469 (audit, okW at fuel 608): `saltbuild EXIT=1`, **ONE error, at :27:69**: `decide` proved `okRun layW … 608 s0W = true` false. Plain `grep -c error` reads 1. | **HOLDS** |
| MV5 | 4 logs (bf-466 the price probe, 467, 468, 469) against the bound 5; P2, every O95 row held. No file that existed before the pin is modified: `git diff --name-only --diff-filter=MDR 398855e^..HEAD -- '*.lean' tools/ brownfield/tools/` lists 0. **As written ("over EACH of this row's commits lists 0 files") the check is FALSE**: 6d4d1ec modifies the pin file (its ADDENDUM 1, which the file itself allows) and 6847a1a modifies this row's own object and red (the bf-467 fix). | **budget HOLDS; the edit clause HOLDS in substance and is FALSE as worded** |

**4 of 5 HOLD; MV5's wording is a pin defect, the second in two rows** (row 728's MZ5 was branch-wide; this one, written to fix
it, forbade the row's own fixes). The check that says what both meant is the one above: the population that existed BEFORE the
pin (`<pin>^..HEAD`).

## The unplanned red, bf-467 (`saltbuild EXIT=1`, 4 errors)
All four were `cares_versions_x86_mainV`'s. I projected `closedV` as a flat four-way conjunction; it is `(count ∧ writer₁) ∧
(size ∧ writer₂)`, one pair per version, as `cares_versions_x86` states it. `.1` was therefore the pair (Application type mismatch
:35:27), and `.2.1` met `okW`'s table against the size function's, which the unifier tried to reduce rather than mismatch
(maximum recursion depth :36:74); the other two were the `#check` and `#print` of the missing declaration. The three walks were
GREEN at this first build. Fixed by the projections `.1.1 .1.2 .2.1 .2.2`.

## What it says, and what it does not
- With rows 727 and 728, the version theorem at "a" is closed end to end on the main side: no hypothesis, no resource exit.
- One input, two layouts (layZ, layW), rooms set to the sizes by the witness's choice; the bytes the writers produce stay L2's.
- The method needs only word runs, never the x86 machine: the right disjunct of G's conclusion names a WORD state. `okRun` is
  linear and generic; any closed witness of a G-shaped theorem lands on its main side by one measured fuel and one `decide`.
- The general fact (no RES for every input under a room bound) is still open: it needs a frame bound for table calls.
- The GROUND census is unchanged by this row (it reads applications; `cares_versions_x86` was GROUNDED at row 727).
