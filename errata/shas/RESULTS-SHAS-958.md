# RESULTS — a tie between two marks, and a reader with public clones only (row 958)

The predictions are `PREDICTIONS-SHAS-958.md`, pinned in this branch's first commit (9a46173f), before the tool changed. The
tie's words, arm A20, `mutants_958.py` and the three widened pins are one commit (5b245be6). The census's header says what
each class means. The row comes from a non-author read of #154 at 3347614a: 0 HIGH, 0 MED, 1 LOW, 3 NOTES. LOW 1 and NOTE 2
are taken here. NOTE 1 (a page cannot cite its own head) and NOTE 3 (the private-store figures are the author's) need no
change.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with `--forge`.

| rev | tool | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3347614a | row 957 | `KNOWN-SHAS.tsv` | 1,797 | 1,199 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |
| 5b245be6 | row 958 | `KNOWN-SHAS.tsv` | 1,800 | 1,202 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |
| 5b245be6 | row 958 | header only | 1,800 | 1,202 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 40 + 28 | 1 |

The 3 new tokens are PUBLIC cites of 3347614a in the predictions page. The 3347614a row was read after that head was pushed.
Before a push, a branch's own commit shas on its own pages read PRIVATE, and unknown.

## The predictions, scored
- **PR1 HOLDS.** At 5b245be6 with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows. Outside `errata/shas/`, the
  1,749 TSV rows (class, file, line, token) equal 3347614a's, row for row. A control changed one outside row's class in a copy
  of the 5b245be6 TSV, and the comparison reported it, 1 row on each side. `KNOWN-SHAS.tsv` is unchanged: 33 keys, 68 cites.
- **PR2 HOLDS.** With A20 added and the rule unchanged, the selftest read 29 arms, 0 failed. A20's two rows read MARKED and
  CHECK, as pinned.
- **PR3 HOLDS.** Before the pins were widened, `mutants_957.py` was run on the tree with A20 added. It read 18 killed and 15 as
  pinned. Each of the other three failed exactly one arm more than its pin, A20:
  - M1, no mark.
  - M11, no CHECK.
  - M16, the farthest mark.

  With those three widened in place, `mutants_958.py` read 19 run, 19 killed, 19 as pinned on its first run. M19 failed
  exactly A20. Its change is the read's own edit: `<=` in the nearest test, so a tie goes to the later mark.
- **PR4 HOLDS.** See "Stability".

## What the new arm guards
| arm | its text | the mutant it kills |
|---|---|---|
| A20 | `not public A B` + blanks as long as `A` and its two spaces + `not public`: B is as far from either mark | M19, a tie goes to the later mark (A20 also fails under M1, M11 and M16) |

## NOTE 2
`RESULTS-SHAS-955.md` ("The run") gets a dated insertion after its sentence on a reader with `--public` alone. The figures in
it are runs at 3347614a. The run without stores used the four public clones (full clones) and gave neither `--private` nor
`--forge`:

| stores | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | NOWHERE | unknown CHECK | rc |
|---|---|---|---|---|---|---|---|---|---|---|
| public clones only | 1,780 | 1,199 | 197 | 68 | 37 | 39 | 0 | 240 | 9 | 3 |
| the run shape above | 1,797 | 1,199 | 212 | 70 | 28 | 39 | 40 | 209 | 0 | 0 |

The 17 rows that only the second run has are all all-digit tokens: 15 MAPPED and 2 MARKED. The read's own run, from blobless
clones at master 405f5633 with row 956's tool, gave the same MAPPED, 197.

## Stability
- The selftest ran 10 times: 29 arms, 0 failed, 0 skipped, each time.
- `mutants_958.py` ran 3 times: 19 of 19 killed as pinned, each time.
- It runs the same mutant list that `mutants_955.py`, `mutants_956.py` and `mutants_957.py` build and import, so each of those
  pins was checked in each run.

## Limits
- The rule did not change, so A20 is a pin, not a fix. The read ran the census at 3347614a with `<=` in place, on public
  clones only, and its 1,780 rows were byte-identical to the head's. So no real row's class rests on a tie today.
- NOTE 1's limit from row 956 stands: a mark that closes one cite and sits just before the next, with no token between, is
  read as the next cite's mark (`RESULTS-SHAS-956.md`, "Limits").

## Addendum 1 (2026-12-14, row 959): the census at the pushed head
PR1 names this branch's head, but the table above scores it at 5b245be6, the commit that changed the tool. The branch was
pushed at d228f164, which merges master a2ea43d5 into it with no file change. A non-author read of #155 (its NOTE 5) asked
for the census there. It was run for row 959, in the run shape above with `--forge`:

| rev | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| d228f164 | `KNOWN-SHAS.tsv` | 1,815 | 1,217 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |

It reads 156 files. Outside `errata/shas/`, its 1,749 TSV rows equal 3347614a's, row for row, in the same comparison and with
the same control as PR1. The 15 tokens it adds over 5b245be6 are PUBLIC cites on this directory's pages. So PR1 holds at
the pushed head. The TSV is byte-equal to the one at master bf643922, the merge of #155.
