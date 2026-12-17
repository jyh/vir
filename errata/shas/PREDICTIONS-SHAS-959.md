# PREDICTIONS — the reverse tie, and four page notes (row 959), pinned before the tool changes

Pinned 2026-12-14 on branch row959, off master bf643922 (the merge of jyh/vir#155), before `sha_census.py` or any page is
edited. The row comes from the non-author read of #155 at d228f164: 0 HIGH, 0 MED, 2 LOW, 7 NOTES. This row takes LOW 1,
LOW 2 and NOTES 1, 4 and 5. NOTE 2 (the wording of a gate count in the author's post) and NOTES 3, 6 and 7 (limits) need
no change.

## What will be built
- **LOW 2: the reverse tie is pinned.** Row 958's arm A20 pins one side of a tie: the second token is as far from the mark
  after it as from the mark before it, and the region before holds the first token. The other side has no arm. Here the
  first token is as far from either mark, and only the region after it holds a token. Today the mark before decides, so the
  first token reads MARKED. The read found that a tool that joins both regions on a tie reads it CHECK, and the selftest
  stays green. The rule does not change.
  - A new arm, A21, is A20's mirror: `not public` + a gap + `A B` + one blank + `not public`. The gap is as long as `B`
    plus its two spaces, so A is the same distance from both marks.
  - A reads MARKED: on the tie the mark before decides, and nothing stands between that mark and A.
  - B reads MARKED: the mark after it is 1 character away, the mark before is far, and nothing stands between.
  - A new mutant, M20, joins the two regions on a tie, so a tie reads the worse of the two marks.
  - The words in CLASSES do not change; they already say the mark before is the nearest on a tie. `mark_class`'s docstring
    names A21 beside A20.
- **LOW 1: `RESULTS-SHAS-956.md`'s PC2 gets a dated sentence.** PC2 cites `RESULTS-SHAS-955.md:64`, dated once to line 65.
  Row 958's insertion in `RESULTS-SHAS-955.md` ("The run") adds seven lines, so the row is now at line 72 (measured at
  bf643922). NOTE 4's sentence below moves it again. The sentence will name the row by its place: the first cite in Addendum
  1's LOW 1 bullet, and the only CHECK row on that page.
- **NOTE 4: `RESULTS-SHAS-955.md`'s 12-10 insertion gets a dated sentence.** It says "9 CHECK rows unknown", which holds
  only with `--known`. Measured at 3347614a with the four public clones and that rev's tool, before this pin:
  - with `--known errata/shas/KNOWN-SHAS.tsv`: rc 3, 9 unknown CHECK rows;
  - with no `--known`: rc 3, 37 unknown CHECK rows (all of them).
  - The class counts are the same in both runs (TOKENS 1,780 · PUBLIC 1,199 · MAPPED 197 · MARKED 68 · CHECK 37 · HASH 39 ·
    NOWHERE 240).
- **NOTE 5: `RESULTS-SHAS-958.md` gets an addendum with the census at the pushed head.** Its PR1 is scored at 5b245be6, but
  the prediction names the branch's head. Measured at d228f164 in the run shape of `RESULTS-SHAS-955.md` ("The run"), with
  `--forge`, before this pin: rc 0, FILES 156, TOKENS 1,815, PUBLIC 1,217, MAPPED 212, MARKED 70, CHECK 28, HASH 39,
  PRIVATE 40, FORGE 0, NOWHERE 209, 0 + 0 unknown. Its TSV is byte-equal to master bf643922's.
- **NOTE 1: a page says how the mutants run.** `python3 -I errata/shas/mutants_958.py` dies with ModuleNotFoundError,
  because `-I` drops the script's directory from the import path, and each mutants file imports the one before.
  `mutants_959.py` puts its own directory on the path before it imports, so it runs with or without `-I`. The older files
  are not changed for this, and `RESULTS-SHAS-959.md` says how each one runs.
  *(2026-12-16, row 962: "each mutants file imports the one before" is false for `mutants_955.py`, which imports no
  sibling; `python3 -I -B errata/shas/mutants_955.py` reads rc 0, 10 of 10 as pinned, at cd8edbba. Only `mutants_956.py` to
  `mutants_958.py` import the file before them. Found by a non-author read of #156, its LOW 1.)*
  *(2026-12-16, row 963: the note above says "Only `mutants_956.py` to `mutants_958.py` import the file before them". That
  is false as written: `mutants_959.py` imports `mutants_958.py`, and `mutants_962.py` imports `mutants_959.py`; each puts
  its own directory on the path first. Of `mutants_955.py` to `mutants_958.py`, only the last three import the file before
  them, and only those three die under `-I`. Found by a non-author read of #157, its W1 LOW.)*
- **The record:**
  - `mutants_959.py` runs row 958's nineteen mutants plus M20.
  - This page and `RESULTS-SHAS-959.md`.
  - A STATUS row 959 note in the census's docstring.

## Predictions
- **PR1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows once the
  branch is pushed. Outside `errata/shas/`, the 1,749 TSV rows (class, file, line, token) equal bf643922's, row for row,
  because the rule is unchanged and no page outside this directory is edited. Inside it, the CHECK row on
  `RESULTS-SHAS-955.md` stays CHECK and moves down by the lines NOTE 4's sentence adds. Before the push, the only unknown rows
  are this branch's own commit shas on its own pages. `KNOWN-SHAS.tsv` keeps its 33 keys and 68 cites.
- **PR2, A21 holds on today's rule, and red comes from the mutant.** No rule changes, so A21 passes from the moment it is
  added. With A21 added, the selftest reads 30 arms (29 when A11 is skipped), 0 failed.
- **PR3, mutants.** `mutants_959.py` runs 20 mutants, and all 20 are killed, each failing exactly its pinned arms.
  - M20 fails exactly A21. A reads CHECK, because B stands in the region after it. A20 still passes under M20. Its tie is
    on B, and the region before B already holds A, so the joined region gives the same CHECK. No other arm has a tie.
  - Three old pins widen by A21, each in place in the file that defines it:
    - M1 (no mark): both A21 rows read PRIVATE.
    - M16 (farthest mark): B takes the mark before it, and A stands between, so B reads CHECK. A's two marks are equally
      far, and the strict test keeps the first, so A still reads MARKED.
    - M19 (a tie goes to the later mark): A takes the mark after it, and B stands between, so A reads CHECK.
  - The other seventeen keep their pins.
    - M11 (no CHECK): A21 has no CHECK row.
    - M13 moves the end of the region after a token. B decides by the mark after it, and no token stands in that region at
      either end.
    - M14 moves the start of the region before a token. A decides by the mark before it, and no token stands in that region
      at either start.
    - M6 widens the window after a token, and A21's two marks are already inside both windows.
    - A21 has one line (M2), no table (M7), no `local` mark (M8), no "on no ref" (M9), and no all-digit token (M3). Its
      tokens are stored commits that are not mapped (M4, M10).
    - A21 adds no PRIVATE or CHECK row, so the KNOWN arms, R1 and R2 see the same rows (M5, M12, M15, M17, M18).
- **PR4, stability.** The selftest, run 10 times, reads 0 failed each time. `mutants_959.py`, run 3 times, reads 20 of 20 as
  pinned each time; one of the three runs uses `python3 -I`.
- **PR5, no real row rests on a reverse tie.** The census at bf643922 with M20's change in a copy of the tool gives a TSV
  byte-equal to the unchanged tool's. The #154 read found every row at 3347614a byte-identical with `<=` in place. A tie
  whose two regions disagree would have moved under `<=`, and only such a tie can move under M20. So this prediction rests on
  the pages added since 3347614a holding no such tie. This branch adds none.
