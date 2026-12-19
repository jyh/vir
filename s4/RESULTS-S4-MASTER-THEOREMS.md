# RESULTS — the theorems of S4 at this tree's compiler

The predictions are `PREDICTIONS-S4-MASTER-THEOREMS.md`, pinned at b1e688cf before any module of `km/` was built. This page scores them.

**In one line:** every theorem that a page of S4 cites by name for the compiled DEFLATE and the compiled router is also proved over the compiler, the language and the
S3 proofs as they are in this tree, and not only over the older ones that `k7/` pins. No file was edited for it.

## What was built
`km/` is a project with no theorem of its own. It requires the nine packages that these proofs use by path, and a root's require wins over the pins inside `k5/`, `k7/`,
`l3/` and `deflate/`. So the same files of `k5/`, `k7/`, `l3/` and `deflate/` are elaborated over `compiler/`, `l2/` and `s3/` as they are here. Between 859bce8b and
here those three gained the fixed-width layer: 28 of the 155 modules of this tree that the proofs imported at #172, directly or not, differ, and 6 are new. *(Corrected: the page said
153, which is the count from the predictions' six root files alone.)*
Then the two files with the theorems at the test's addresses, `DeflateAt.lean` and `RouterAt.lean`, were run in `km/` by the same scripts as before.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| KM1 | the probe is green in `km/` and red in `k7/` | **HOLDS** | in `k7/`: unknown constant `VIRC.WCode.mop` |
| KM2 | at most two files need an edit | **HOLDS** | none does |
| KM3 | no statement changes; the three standard axioms | **HOLDS** | runs s4km-001 (DEFLATE: 16 theorems of `DeflateAt.lean` and 6 of K7) and s4km-002 (the router: 13 of `RouterAt.lean`), `saltbuild EXIT=0` |
| KM4 | 14,173 instructions, and the 2,048 runs pass | **HOLDS** | the kernel counts 14,173, and 731 and 651 for the router |
| KM5 | the whole build in less than 45 minutes | **HOLDS** | 37 minutes, waits for the build lock included |

**The controls.** KX1 is KM1's red half. KX2: in `km/`, `K7.noCall (.mop q os k) = false` is green by `rfl`, and the same with `= true` is red. So K7's
definitions are over this tree's compiler, and the new form counts as a call.

**Build it:** in a checkout of its own, `km/` with mathlib and x86lean as `km/lake-manifest.json` pins them; then `K7=…/km s4/s4-deflate-at.sh NAME WORK` and
`K7=…/km s4/s4-router-at.sh NAME`. In a checkout that also builds `k7/`, the two replace each other's builds of `k5/`, `k7/`, `l3/` and `deflate/`.

## What a non-author read found, at a06c0e16
**One theorem that S4 cites was not built here.** `K7.router_x86_tied`, which `RESULTS-S4-ROUTER.md` names first, is in `k7/K7/RouterTied.lean`, and nothing that `km/` built imports that file. The reader built it over this
tree, and it holds. `KM.lean` imports it now. So that the sentence at the top is a check and not a memory:
- `km/cited.py` reads the names from the pages and looks them up in the sources: 57 theorems at #172, 36 declared in the two s4 files and 21 elsewhere. It failed if one of the 21 was not in
  `km/Audit.lean`; without `router_x86_tied` there, it did. It asks more now (next section).
- Run s4km-003 prints the axioms of the 21 over this tree's compiler: none outside propext, Classical.choice and Quot.sound. Its line `S4-KM` says that the compiler has the form `mop`.
- Run s4km-004 is KM1's red half, kept: the probe run in `k7/`, whose compiler is the one at 859bce8b, fails with an unknown constant. The log itself names no directory. Runs s4km-001 and s4km-002 do not show which compiler they were built over; these two do.

## The running times, and every cited theorem printed
The two pages with a running time (`RESULTS-S4-DEFLATE-TIME.md`, `RESULTS-S4-ROUTER-TIME.md`) are later than #172. Their theorems hold over this tree's compiler too, with no file edited for it.
A second reading of #172 found that 11 of the 36 theorems declared in the two s4 files had no axiom line in any log: they were elaborated, with no error, and that was all that was known of them.
- The pages cite 76 theorems now: 44 declared in the two s4 files and 32 elsewhere. Each has a `#print axioms` line, in its own s4 file or in `km/Audit.lean`.
- `km/cited.py` fails if one has none, and, given the logs, if one has no answer there or an answer outside propext, Classical.choice and Quot.sound.
- Runs s4km-005 (`km/Audit.lean`), s4km-006 (`DeflateAt.lean`) and s4km-007 (`RouterAt.lean`), all in `km/`: 76 of 76, and no axiom outside the three.

**Ask it:** `python3 km/cited.py s4/logs/s4km-005.log s4/logs/s4km-006.log s4/logs/s4km-007.log`.

## Limits
- `km/cited.py` is a check of texts. It sees names in backquotes on the pages `s4/RESULTS-*.md`: not a theorem that a page only describes or names inside a longer code span, and not one that only
  a predictions page names. It does not know over which compiler a log was made. Nothing in CI runs it.
- **It is this tree's compiler at this commit.** A later change to `compiler/`, `l2/` or `s3/` needs the build again; nothing in CI makes it.
- **Neither program uses the fixed-width layer.** The theorems hold over a compiler that has it, and say nothing new of it.
- `l3/`, `k5/`, `k7/` and `deflate/` still pin 859bce8b for their own builds, and their counts are of those.
- Read by a non-author at a06c0e16, and the changes after it by a second at b4850704. The section on the running times, and `km/cited.py` as it is now, are later than both.
