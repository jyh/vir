# RESULTS — the reverse tie, and four page notes (row 959)

The predictions are `PREDICTIONS-SHAS-959.md`, pinned in this branch's first commit (a14882bb), before the tool or any page
changed. Arm A21, `mutants_959.py` and the three widened pins are one commit (a9cae4b4). The three dated notes on the older
pages are one commit (ad27f598). The census's header says what each class means. The row comes from a non-author read of
#155 at d228f164: 0 HIGH, 0 MED, 2 LOW, 7 NOTES. LOW 1, LOW 2 and NOTES 1, 4 and 5 are taken here.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with `--forge`.

| rev | tool | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| bf643922 | row 958 | `KNOWN-SHAS.tsv` | 1,815 | 1,217 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |
| ad27f598 | row 959 | `KNOWN-SHAS.tsv` | 1,834 | 1,236 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |
| ad27f598 | row 959 | header only | 1,834 | 1,236 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 40 + 28 | 1 |

The 19 new tokens are PUBLIC cites on this directory's pages: 11 on the predictions page, 1 in `RESULTS-SHAS-956.md`'s note
and 7 in `RESULTS-SHAS-958.md`'s addendum (the note in `RESULTS-SHAS-955.md` cites no commit). This page adds
cites of this branch's own commits. Before a push they read PRIVATE, and unknown; the census at the pushed head is the
check, and it is not on this page, because a page cannot cite its own head.

## The predictions, scored
- **PR1 HOLDS.** At ad27f598 with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows. Outside `errata/shas/`, the
  1,749 TSV rows (class, file, line, token) equal bf643922's, row for row. A control changed one outside row's class in a copy
  of the ad27f598 TSV, and the comparison reported it, 1 row on each side. The CHECK row on `RESULTS-SHAS-955.md` is still
  CHECK, now at line 74: NOTE 4's sentence adds two lines above it. `KNOWN-SHAS.tsv` is unchanged: 33 keys, 68 cites.
- **PR2 HOLDS.** With A21 added and the rule unchanged, the selftest read 30 arms, 0 failed. A21's two rows read MARKED and
  MARKED, as pinned.
- **PR3 HOLDS.** Before the pins were widened, `mutants_958.py` was run on the tree with A21 added. It read 19 killed and 16 as
  pinned. Each of the other three failed exactly one arm more than its pin, A21:
  - M1, no mark.
  - M16, the farthest mark.
  - M19, a tie goes to the later mark.

  With those three widened in place, `mutants_959.py` read 20 run, 20 killed, 20 as pinned on its first run. M20 failed
  exactly A21. Its change is the read's own: on a tie, the two regions are joined, so a tie reads the worse of the two marks.
- **PR4 HOLDS.** See "Stability".
- **PR5 HOLDS.** The census at bf643922 with M20's change in a copy of the tool gave a TSV byte-equal to the unchanged
  tool's: 1,815 rows, rc 0. The same held at ad27f598 (1,834 rows), so this branch adds no tie whose two regions disagree. A
  control confirmed that the copy differs from the tool. To run it again, apply M20's span from `mutants_959.py` to a copy of
  the tool and run the copy in the run shape above.

## What the new arm guards
| arm | its text | the mutant it kills |
|---|---|---|
| A21 | `not public` + blanks as long as `B` and its two spaces + `A B not public`: A is as far from either mark | M20, a tie joins both regions (A21 also fails under M1, M16 and M19) |

A20 and A21 are the two sides of one tie. In A20 the region before the tied token holds a token. In A21 only the region
after it does. Today the mark before decides both. M19 (the later mark decides) fails both, and M20 (the worse mark
decides) fails only A21.

## The notes
- **LOW 1.** `RESULTS-SHAS-956.md`'s PC2 has a dated sentence. The row it cites was at line 72 from 1a98f6b5 on, and is at
  line 74 after NOTE 4's sentence. The sentence names the row by its place, which does not move: the first cite in Addendum
  1's LOW 1 bullet, and the only CHECK row on that page.
- **NOTE 1.** `python3 errata/shas/mutants_959.py` runs with or without `-I`. Under `-I`, Python leaves the script's directory
  off the import path, and each mutants file imports the one before it. So `mutants_959.py` adds its own directory to the
  path first. The older entry files, `mutants_955.py` to `mutants_958.py`, run only as `python3 errata/shas/mutants_95N.py`.
  Under `-I` the file `mutants_958.py` still dies with ModuleNotFoundError (measured at bf643922 and at ad27f598). Each run
  copies the tool into a scratch directory, applies one mutant there, and runs the copy's `--selftest` with the same Python
  executable. *(2026-12-16, row 962: the sentence before the last two does not hold for `mutants_955.py`, which imports no
  sibling and runs under `-I` too: `python3 -I -B errata/shas/mutants_955.py` reads rc 0, 10 of 10 as pinned, at cd8edbba.
  Only `mutants_956.py` to `mutants_958.py` die under `-I`, each with ModuleNotFoundError. "Each mutants file imports the one
  before it" fails the same way. Found by a non-author read of #156, its LOW 1; `RESULTS-SHAS-962.md` has the runs.)*
- **NOTE 4.** `RESULTS-SHAS-955.md`'s 12-10 insertion has a dated sentence. Its "9 CHECK rows unknown" is counted with
  `--known`. Both runs were at 3347614a, with the four public clones and that rev's tool:

  | `--known` | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | NOWHERE | unknown CHECK | rc |
  |---|---|---|---|---|---|---|---|---|---|
  | `KNOWN-SHAS.tsv` | 1,780 | 1,199 | 197 | 68 | 37 | 39 | 240 | 9 | 3 |
  | none | 1,780 | 1,199 | 197 | 68 | 37 | 39 | 240 | 37 | 3 |

- **NOTE 5.** `RESULTS-SHAS-958.md` has Addendum 1: the census at the pushed head d228f164 reads rc 0 with 0 + 0 unknown. Its
  TSV is byte-equal to the one at bf643922, and its 1,749 outside rows equal 3347614a's, row for row. So PR1 holds at the
  head the prediction names.

## Stability
- The selftest ran 10 times: 30 arms, 0 failed, 0 skipped, each time.
- `mutants_959.py` ran 3 times, the third under `python3 -I`: 20 of 20 killed as pinned, each time.
- It runs the same mutant list that `mutants_955.py` to `mutants_958.py` build and import, so each of those pins was checked in
  each run.

## Limits
- The rule did not change, so A21 is a pin, not a fix. PR5 measured that no real row's class rests on a tie whose regions
  disagree, at bf643922 and at ad27f598.
- No workflow runs the census's selftest or the mutants. Each pin is run by the author, and a reader can run it again.
- The pin-before-change order is shown by commit ancestry only: the branch is pushed once, with all its commits.
- NOTE 1's limit from row 956 stands: a mark that closes one cite and sits just before the next, with no token between, is
  read as the next cite's mark (`RESULTS-SHAS-956.md`, "Limits").
