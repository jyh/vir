# RESULTS — STATUS-vir row 739 V3: `cares_versions_x86j_closedV` on its MAIN side (pinned f714b3e)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (f714b3e); the objects, committed
before any build (3c4126d); bf-538 (green); ADDENDUM 1; bf-539 (the red).

**At the name "a", all four compiled HARDENED functions reach `done` with the right words, and none takes the resource exit.**
`Brownfield.S2BXJ.cares_versions_x86j_mainV`: the hardened 1.11.0 count, the hardened 1.11.0 writer in its room, the hardened
1.12.0 size function and the hardened 1.12.0 writer in its room each have an x86 run R3-related to a word run that ends `done`,
with words VRel-related to its L2 value; no hypothesis, no resource disjunct.

| id | measured | verdict |
|---|---|---|
| HM1 | X86MainEj `cmp` 0 against the pinned dry run's scratch copy (52 lines, 3,279 B). | **HOLDS** |
| HM2 | bf-538, the FIRST build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `okKj`, `okWj`, `okEj`, `cares_versions_x86j_mainV` on [propext, Classical.choice, Quot.sound]; the `#check` (:48), counted in its own block of the log: 4 × `∃ mm`, 4 × `S3.R3`, 4 × `done ws`, 4 × `VRel`, **0 `∨`, 0 `ResWhy`**. | **HOLDS** |
| HM3 | The `#eval`s: count **123** (row 735's stop, as pinned); writers **647 and 647**: 647 − 608 = **39 = 3 × 13** for each, a positive multiple of 3 and EQUAL. Every stop below its fuel (1000, 2000). So 13 poison statements execute on each writer's run at "a". | **HOLDS** |
| HM4 | bf-539 (audit, okWj at fuel 10): `saltbuild EXIT=1`, **ONE error, at :28:72** (`decide` proved the proposition false), as ADDENDUM 1 placed it. | **HOLDS** |
| HM5 | 2 logs (bf-538, bf-539) against the bound 3. `git diff --name-only --diff-filter=MDR f714b3e^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 3 new files: the control). | **HOLDS** |

**5 of 5 HOLD.**

## Where row 739 stands
V1–V3 DONE in 6 logs (bf-534..539), every object green at its first build, every red at its placed sites. Left: V4, the x86j
census (HEADLINES-BROWNFIELD-X86-HARDENED.tsv re-run at the new head by `git grep` of column-0 x86j theorems, then
`harness/headline_apps.py`). Row 739: 6 of 6–13 logs spent.
