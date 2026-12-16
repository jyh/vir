# PREDICTIONS — the near tie, and the `-I` sentence (row 962), pinned before the tool changes

Pinned 2026-12-16 on branch row962, off master cd8edbba (the merge of jyh/vir#156), before `sha_census.py` or any page is
edited. The row comes from the non-author read of #156 at 055fd091: 0 HIGH, 0 MED, 1 LOW, 1 NOTE. This row takes both.

## What will be built
- **NOTE 1: the near tie is pinned.** Row 959's arm A21 pins a tie on its first token: A is 11 characters from the mark
  before it and 11 from the mark after it, and the mark before decides. A distance that is one character off is not pinned.
  Two mutants show it:
  - M21 adds 1 to the distance to the mark after a token.
  - M22 subtracts 1 from the distance to the mark before a token.
  Each turns A21's tie into a strict win for the mark before, which A21 reads the same way, and so does every other arm.
  Measured before this pin at cd8edbba, with each change applied to a copy of the tool and run through `mutants_955.main`:
  both SURVIVED, and each copy's selftest read rc 0 with no arm failed. The rule does not change.
  - A new arm, A22, is A21 with the gap one blank longer: `not public` + a gap as long as `B` and three spaces + `A B` + one
    blank + `not public`. A is 12 characters from the mark before it and 11 from the mark after it.
  - A reads CHECK: the mark after it is strictly nearer, and B stands between A and that mark.
  - B reads MARKED: the mark after it is 1 character away, and nothing stands between.
  - Under M21 or M22, A's two distances are equal (12 and 12, or 11 and 11), so the mark before decides and A reads MARKED.
  - The words in CLASSES do not change. `mark_class`'s docstring names A22 beside A20 and A21.
- **LOW 1: the `-I` sentence is corrected.** `mutants_959.py`'s docstring and `RESULTS-SHAS-959.md` say that
  `mutants_955.py` to `mutants_958.py` run only without `-I`. `PREDICTIONS-SHAS-959.md` says that each mutants file imports
  the one before. Both are false for `mutants_955.py`, which imports no sibling. Measured before this pin at cd8edbba:
  - `python3 -I -B errata/shas/mutants_955.py`: rc 0, 10 run, 10 killed, 10 as pinned;
  - `mutants_956.py`, `mutants_957.py` and `mutants_958.py` under `-I`: each rc 1, ModuleNotFoundError.
  What changes:
  - `mutants_959.py`'s docstring is corrected. It is a tool, not a pinned page.
  - `RESULTS-SHAS-959.md` gets a dated sentence after its NOTE 1 bullet, and `PREDICTIONS-SHAS-959.md` a dated note after
    its NOTE 1 bullet. Neither page's words change.
  - The new entry file, `mutants_962.py`, puts its own directory on the import path, as `mutants_959.py` does, so it runs
    with or without `-I`.
  - The sentence's copies: a search of every tracked text file at cd8edbba, flattened and case-folded, finds it in those
    three files only. #156's body carries it too. The forge keeps a body's edit history, so the correction is named in this
    row's PR body, and #156's body is not edited.
- **The record:**
  - `mutants_962.py` runs row 959's twenty mutants plus M21 and M22.
  - This page and `RESULTS-SHAS-962.md`.
  - A STATUS row 962 note in the census's docstring.

## Predictions
- **PR1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows once the
  branch is pushed. Outside `errata/shas/`, the 1,749 TSV rows (class, file, line, token) equal cd8edbba's, row for row,
  because the rule is unchanged and no page outside this directory is edited. Before the push, the only unknown rows are
  this branch's own commit shas on its own pages. `KNOWN-SHAS.tsv` keeps its 33 keys and 68 cites. Measured at cd8edbba
  before this pin, in the run shape of `RESULTS-SHAS-955.md` ("The run"), with `--forge`: rc 0, FILES 158, TOKENS 1,855,
  PUBLIC 1,257, MAPPED 212, MARKED 70, CHECK 28, HASH 39, PRIVATE 40, FORGE 0, NOWHERE 209, 0 + 0 unknown.
- **PR2, A22 holds on today's rule, and red comes from the mutants.** No rule changes, so A22 passes from the moment it is
  added. With A22 added, the selftest reads 31 arms (30 when A11 is skipped), 0 failed. A22's rows read CHECK and MARKED.
- **PR3, mutants.** `mutants_962.py` runs 22 mutants, and all 22 are killed, each failing exactly its pinned arms.
  - M21 and M22 each fail exactly A22.
  - Three old pins widen by A22, each in place in the file that defines it:
    - M1 (no mark): both A22 rows read PRIVATE.
    - M11 (no CHECK): A reads MARKED.
    - M16 (the farthest mark): A takes the mark before it (12 is farther than 11) and reads MARKED. B takes the mark before
      it, A stands between, and B reads CHECK.
  - The other seventeen keep their pins.
    - M19 (a tie goes to the later mark) and M20 (a tie joins both regions): A22 has no tie (A: 12 and 11; B: 22 and 1).
    - M13 ends the region after a token at its mark's start, and A's region after still holds B. M14 starts the region before
      a token at its mark's end, and A and B each decide by the mark after.
    - M6 widens the window after a token, and A22's two marks are already inside both windows.
    - A22 has one line (M2, M5), no table (M7), no `local` mark (M8), no "on no ref" (M9), and no all-digit token (M3). Its
      tokens are stored commits that are not mapped (M4, M10).
    - A22's CHECK row adds an unknown row to R1's run, which reads rc 1 already, and a known row to R2's, which still reads
      rc 0 (M17). The KNOWN arms judge only A15's and A16's rows (M12, M15, M18).
- **PR4, stability.** The selftest, run 10 times, reads 0 failed each time. `mutants_962.py`, run 3 times, reads 22 of 22 as
  pinned each time; one of the three runs uses `python3 -I`.
- **PR5, no real row rests on a near tie.** The census at cd8edbba gives a TSV byte-equal to the unchanged tool's, both with
  M21's change in a copy of the tool and with M22's. A real row moves under either one only if its two marks are one
  character apart in distance, the mark after it is the nearer, and the two regions disagree. The read of #156 found that no
  real row moves; this measures it. The same holds at this branch's head.
