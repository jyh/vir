# RESULTS — the near tie, and the `-I` sentence (row 962)

The predictions are `PREDICTIONS-SHAS-962.md`, pinned in this branch's first commit (b8496d41), before the tool or any page
changed. Arm A22, `mutants_962.py` and the three widened pins are one commit (9c1b43de). The `-I` correction is one commit
(d9b972e0): `mutants_959.py`'s docstring, and the dated notes on `RESULTS-SHAS-959.md` and `PREDICTIONS-SHAS-959.md`. The
census's header says what each class means. The row comes from a non-author read of #156 at 055fd091: 0 HIGH, 0 MED, 1 LOW,
1 NOTE. Both are taken here.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with `--forge`.

| rev | tool | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| cd8edbba | row 959 | `KNOWN-SHAS.tsv` | 1,855 | 1,257 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |
| d9b972e0 | row 962 | `KNOWN-SHAS.tsv` | 1,865 | 1,267 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 0 + 0 | 0 |

The 10 new tokens are PUBLIC cites of master's commits on this directory's pages: on the predictions page and in the two
dated notes. This page adds cites of this branch's own commits. Before a push they read PRIVATE, and unknown. The census at
the pushed head is the check, and it is not on this page, because a page cannot cite its own head.
*(2026-12-16, row 963: these counts take the run shape's stores. Without the MetaPRL arm's stores, every rev reads 2 fewer
tokens: 1,853 at cd8edbba, and 1,877 at 3c25d604 against 1,879 with them, both rc 0, with 1,747 rows outside this directory
against 1,749. The two rows only the stores give are on `RESULTS-3.md`, lines 43 and 78: all-digit commit ids of the arm's
tools repository, which has no public copy. The census counts an all-digit token only where a store resolves it, as
`RESULTS-SHAS-955.md` says in its 12-10 note. Found by a non-author read of #157, its W3 NOTE; `RESULTS-SHAS-963.md` has the
runs.)* *(2026-12-17, row 964: "every rev" in the note above holds at the revs it names, not at every rev. At 3ad73f05,
before the two cites entered `RESULTS-3.md` (at 978b2ee3 and 11285284), the census reads TOKENS 33 with the stores and 33
without them. Found by a non-author read of #160, its NOTE F3; `RESULTS-SHAS-964.md` has the runs.)*

## The predictions, scored
- **PR1 HOLDS.** At d9b972e0 with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows. Outside `errata/shas/`, the
  1,749 TSV rows (class, file, line, token) equal cd8edbba's, row for row. A control flipped one outside row's class in a
  copy of the TSV, and the comparison reported 1 row on each side. `KNOWN-SHAS.tsv` is unchanged: 33 keys, 68 cites.
- **PR2 HOLDS.** With A22 added and the rule unchanged, the selftest read 31 arms, 0 failed. A22's two rows read CHECK and
  MARKED, as pinned.
- **PR3 HOLDS.**
  - Before the pins were widened, `mutants_959.py` was run on the tree with A22 added. It read 20 killed and 17 as pinned.
    Each of the other three failed exactly one arm more than its pin, A22: M1 (no mark), M11 (no CHECK) and M16 (the
    farthest mark).
  - With those three widened in place, `mutants_962.py` read 22 run, 22 killed, 22 as pinned on its first run.
  - M21 and M22 each failed exactly A22. Their changes are the read's own: each shifts one side's distance by 1.
- **PR4 HOLDS.** See "Stability".
- **PR5 HOLDS.** The census at cd8edbba gave a TSV byte-equal to the unchanged tool's (1,855 rows, rc 0), with M21's change in
  a copy of the tool and again with M22's. The same held at d9b972e0 (1,865 rows), so no real row rests on a near tie, before
  or after this branch. A control confirmed each time that the copy differs from the tool. To run it again, apply the
  mutant's span from `mutants_962.py` to a copy of the tool and run the copy in the run shape above.

## What the new arm guards
| arm | its text | the mutants it kills |
|---|---|---|
| A22 | `not public` + blanks as long as `B` and three spaces + `A B not public`: A is 12 from the mark before it and 11 from the mark after it | M21 (the distance after a token + 1) and M22 (the distance before it − 1). A22 also fails under M1, M11 and M16 |

A21 pins a tie, and A22 pins the case one character from a tie. Under M21 or M22, A21's tie becomes a strict win for the mark
before, and A21 reads the same. A22's strict win for the mark after becomes a tie, and A22 reads MARKED where it should read
CHECK.

## LOW 1: the `-I` sentence
`mutants_959.py`'s docstring said that the older entry files, `mutants_955.py` to `mutants_958.py`, run only without `-I`.
`RESULTS-SHAS-959.md` said the same, and it and `PREDICTIONS-SHAS-959.md` said that each mutants file imports the one
before. Measured at cd8edbba:

| entry file | `python3 -I -B errata/shas/<file>` |
|---|---|
| `mutants_955.py` | rc 0: 10 run, 10 killed, 10 as pinned (it imports no sibling) |
| `mutants_956.py`, `mutants_957.py`, `mutants_958.py` | each rc 1: ModuleNotFoundError (each imports the file before it) |

- `mutants_959.py`'s docstring now says this and names the row. It is a tool, so its words were changed.
- `RESULTS-SHAS-959.md` and `PREDICTIONS-SHAS-959.md` each have a dated note, and their words are unchanged.
- `mutants_962.py` puts its own directory on the import path, as `mutants_959.py` does.
- **The copies.** The sentence was searched for over every tracked text file at cd8edbba, flattened and case-folded, and was
  found in those three files only. #156's body carries it too. The forge keeps a body's edit history, so this row's PR body
  names the correction, and #156's body is not edited.

## Stability
- The selftest ran 10 times: 31 arms, 0 failed, 0 skipped, each time.
- `mutants_962.py` ran 3 times, the third under `python3 -I`: 22 of 22 killed as pinned, each time.
- It runs the same mutant list that `mutants_955.py` to `mutants_959.py` build and import, so each of those pins was checked
  in each run.

## Limits
- The rule did not change, so A22 is a pin, not a fix. PR5 measured that no real row's class moves under either off-by-one
  mutant, at cd8edbba and at d9b972e0.
- Shifts of either distance by a constant are killed in both directions, as far as they were run: by 1 toward either mark,
  and by 2 toward the mark before (M21, M22 and the four below). Four more shifts were run after the pin, each
  through `mutants_955.main` with the pin read beforehand; this was not a prediction. A shift toward the mark after (the
  distance after − 1, or the distance before + 1) failed exactly A20 and A21, whose ties break toward it. A shift of 2 toward
  the mark before (the distance after + 2, or the distance before − 2) failed exactly A22. All four were killed as pinned. To
  run them again, change the constant in M21's or M22's replacement in `mutants_962.py`. A shift that grows with the distance
  (a scale, not a constant) has no arm of its own. *(2026-12-16, row 963: two scales were measured at 3c25d604, each in a
  copy of the tool: the distance after a token times 21/20, and both distances halved, each rounded down. Each changes a
  class on a crafted line, where a token 21 and 20, or 13 and 12, characters from its two marks reads CHECK unchanged and
  MARKED under the scale. Each passes all 31 arms, and the census under each gives a TSV byte-equal to the unchanged
  tool's. Found by a non-author read of #157, its W2 NOTE; `RESULTS-SHAS-963.md` has the runs.)* *(2026-12-17, row 964:
  the crafted line also needs a second token between the token and the mark after; without it each reading is MARKED.
  21 and 13 are the distances before, 20 and 12 the distances after, and the first scale changes only the (21, 20) line
  (`PREDICTIONS-SHAS-963.md` gives the layout). The limit is closed at row 964: a mark counts only within 80 characters
  before the token or 200 after it, so arm A23 tests every pair of distances, and each scale here fails it. Found by a
  non-author read of #160, its NOTES F4 and F2; `RESULTS-SHAS-964.md` has the runs.)*
- No workflow runs the census's selftest or the mutants. Each pin is run by the author, and a reader can run it again.
- The pin-before-change order is shown by commit ancestry only: the branch is pushed once, with all its commits.
