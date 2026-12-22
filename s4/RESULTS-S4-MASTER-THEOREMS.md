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
| KM3 | no statement changes; the three standard axioms | **HOLDS** | runs s4km-001 (DEFLATE: the axioms of 16 theorems of `DeflateAt.lean` and 6 of K7 printed) and s4km-002 (the router: the axioms of 13 of `RouterAt.lean` printed), `saltbuild EXIT=0` |
| KM4 | 14,173 instructions, and the 2,048 runs pass | **HOLDS** | the kernel counts 14,173, and 731 and 651 for the router |
| KM5 | the whole build in less than 45 minutes | **HOLDS** | 37 minutes, waits for the build lock included |

**The controls.** KX1 is KM1's red half. KX2: in `km/`, `K7.noCall (.mop q os k) = false` is green by `rfl`, and the same with `= true` is red. So K7's
definitions are over this tree's compiler, and the new form counts as a call.

**Build it:** in a checkout of its own, `km/` with mathlib and x86lean as `km/lake-manifest.json` pins them; then `K7=…/km s4/s4-deflate-at.sh NAME WORK` and
`K7=…/km s4/s4-router-at.sh NAME`. For the 32 theorems of `km/Audit.lean` alone: `km/logged-build.sh`, as in every other project (2026-12-21); its receipt is
`km/logs/km-002.log` to `km-004.log`, and `harness/reproduce.sh` gates it. In a checkout that also builds `k7/`, the two replace each other's builds of `k5/`, `k7/`, `l3/` and `deflate/`.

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
- The pages cite 77 theorems now: 45 declared in the two s4 files and 32 elsewhere. Each has a `#print axioms` line, in its own s4 file or in `km/Audit.lean`.
- `km/cited.py` fails if one has none, and, given the logs, if one has no answer there, or if the axioms of all its answers in all the logs, taken together, go outside propext,
  Classical.choice and Quot.sound. It also fails on a log without `saltbuild EXIT=0`, without `saltbuild COUNTS err=0`, or without the line S4-KM that reads true,
  and on a log with any other exit, count or S4-KM line beside them; and on a log with an answer that it cannot read (a second read of #173: an answer wrapped
  before its list was skipped while another log answered the same name; a read of #174: so was one in the build tool's form `info: FILE:L:C: ...`,
  and every line that holds an answer's words, anywhere, is now counted against the answers read). A declaration may carry an attribute and modifiers such as `noncomputable` now;
  before, `noncomputable theorem` was not seen, and a cited theorem so declared left the count with no word.
- Runs s4km-010 (`km/Audit.lean`), s4km-013 (`RouterAt.lean`) and s4km-012 (`DeflateAt.lean`): 77 of 77, and no axiom outside the three. Each has the line S4-KM; the two s4
  files print it too now, with a name that does not need to exist, so over the compiler that `k7/` pins it reads false instead of failing.
- `km/cited_reds.py` changes one thing at a time, in a copy of a log or of a Lean file, and runs `cited.py` in a mirror of the tree; it must fail on each, with that one
  thing as the only line of what is wrong. In the logs: a fourth axiom in the answer of `K7.pays`, which two logs answer, read first and read last; that answer
  gone; a fourth axiom in the answer of `S4At.router_back`, a theorem of `RouterAt.lean`; the answer of `K7.pays` wrapped before its list, with its list
  unclosed, in the form `info: FILE:L:C: ...` with a fourth axiom (its prefix read from a committed log), and broken after `depends on` with a
  fourth axiom; and eight changes to the lines that end a log (`EXIT=1`; `err=7`; S4-KM false; S4-KM gone; a bad exit, count or S4-KM line beside a good one, S4-KM
  both before and after), each made to each of the three logs in turn. In the Lean files: the `#print axioms` line of `K7.pays` gone from `km/Audit.lean`, that of
  `router_back` gone from `RouterAt.lean`, and `router_back` declared `noncomputable` with its print gone. 35 changes, and the clean run: 36 runs.
  A second read of #173 found that the earlier version changed the first log only, so a `cited.py` that read the ends of the first log alone passed it, and
  that it never removed a print. `km/cited_backward.py` runs the 36 against four `cited.py` that must miss: the one at 3a29c234 misses exactly the wrapped
  answer, the unclosed list (it refuses it, with two lines), the answer in the form `info: ...` and the one broken after `depends on` (it reads neither, and another log answers
  the name) and the `noncomputable` declaration; one that reads the ends of the first log only misses exactly the 16 changes to the ends of the later logs. The third, the `cited.py`
  of 9ce2ba77 (#174 before a read of it) misses exactly the `info:` answer; the fourth, of 0da6424e (#174's round 2), exactly the broken one, which
  it no longer counted (a round-2 read of #174). Output: `logs/cited-reds-005.log`; `cited-reds-004.log` is the 35 runs of 0da6424e,
  `cited-reds-003.log` the 34 runs of the third version, `cited-reds-002.log` the twelve of the second and `cited-reds-001.log` the eight of the first, each count with its clean run.
- *What a non-author read of #173 found:* `cited.py` kept the last answer to a name, so a fourth axiom in an earlier log passed, while this page said that it fails; and
  s4km-006 and -007 had no line S4-KM, so nothing in them showed the compiler. Runs s4km-005 to -007 are kept as they are. s4km-008 and -009 are runs of versions of
  the two s4 files that were never committed (the probe in another place), made before eight lines of `k7/` were reworded: one comment line in each of four files
  of `k7/K7/`, the same line in the three generators that write three of them, and one heading of `k7/STAGE-K7.md` (#173 and this page said "eight comment lines of
  `k7/K7/`"; a read of #173 counted them). They are kept and cited nowhere.
  s4km-011 is `RouterAt.lean` before a sentence of `router_time`'s docstring was corrected (a second read of #173); s4km-013 is after. A second read also found that
  `cited.py` passed a log with a bad line beside a good one; it does not now.

**Ask it:** `python3 km/cited.py s4/logs/s4km-010.log s4/logs/s4km-013.log s4/logs/s4km-012.log`, and `python3 km/cited_reds.py` and `python3 km/cited_backward.py`
over the same three.

## Limits
- `km/cited.py` is a check of texts. It sees names in backquotes on the pages `s4/RESULTS-*.md`: not a theorem that a page only describes or names inside a longer code span, and not one that only
  a predictions page names. It knows over which compiler a log was made only by the line S4-KM. It does not compare the source hash that a log names with the tree's, so
  an old log answers for a changed theorem; a cited theorem that is deleted or renamed leaves the count silently. Nothing in CI runs it.
- **It is this tree's compiler at this commit.** A later change to `compiler/`, `l2/` or `s3/` needs the build again; nothing in CI makes it.
- **Neither program uses the fixed-width layer.** The theorems hold over a compiler that has it, and say nothing new of it.
- `l3/`, `k5/`, `k7/` and `deflate/` still pin 859bce8b for their own builds, and their counts are of those.
- Read by a non-author at a06c0e16, and the changes after it by a second at b4850704. The section on the running times was read by two more at cb50c63e (#173);
  `km/cited.py` and `km/cited_reds.py` as they are now, and `km/cited_backward.py`, are later.
