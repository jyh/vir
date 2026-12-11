# PREDICTIONS — a tie between two marks, and a reader with public clones only (row 958), pinned before the tool changes

Pinned 2026-12-10 on branch row958, off row957's head 3347614a (jyh/vir#154), before `sha_census.py` is edited. The row
comes from the non-author read of #154: its LOW 1 and NOTE 2. Its NOTE 1 (a page cannot cite its own head) and NOTE 3 (the
private-store figures are the author's) need no change.

## What will be built
- **LOW 1: a tie between two marks is pinned.** When two marks are at the same distance from a token, the mark before the
  token decides: `mark_class` keeps the first mark it finds at the least distance, because its test is a strict `<`. No arm
  pins that, and no mutant changes it. The rule does not change. The CLASSES text and `mark_class`'s docstring say which mark
  wins a tie. A new arm, A20, pins it on the read's input shape, `not public A B` + a gap + `not public`. The gap is as long as
  `A` plus its two spaces, so B is the same distance from both marks.
  - A reads MARKED: the mark before it is 1 character away, the mark after is far.
  - B reads CHECK: on the tie the mark before decides, and A stands between that mark and B.
- **NOTE 2: a dated insertion beside `RESULTS-SHAS-955.md`'s sentence on a reader with `--public` alone.** That sentence says
  PUBLIC, MAPPED and HASH reproduce, the rest read NOWHERE, and the run exits 3. The insertion gives the measured figures:
  - The census at 3347614a with the four public clones (full clones), no `--private` and no `--forge` (measured before this
    pin): rc 3, TOKENS 1,780, PUBLIC 1,199, MAPPED 197, MARKED 68, CHECK 37, HASH 39, NOWHERE 240, unknown-check 9.
  - The same rev with the private stores: TOKENS 1,797, MAPPED 212, MARKED 70, CHECK 28, PRIVATE 40, NOWHERE 209.
  - So PUBLIC, HASH and the exit code reproduce, but MAPPED does not. An all-digit token counts only where a store resolves
    it. MARKED and CHECK are not demoted to NOWHERE without a store.
- **The record:**
  - `mutants_958.py` runs row 957's eighteen mutants plus one new one.
  - This page and `RESULTS-SHAS-958.md`.
  - A STATUS row 958 note in the census's docstring.

## Predictions
- **PR1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows once the
  branch is pushed. Outside `errata/shas/`, every TSV row (class, file, line, token) equals the 3347614a run's rows, so no row
  moves. That follows from the rule being unchanged, and the read already measured it for the `<=` variant (byte-identical,
  1,780 rows). Before the push, the only unknown rows are this branch's own commit shas cited on its own pages.
  `KNOWN-SHAS.tsv` keeps its 33 keys and 68 cites.
- **PR2, A20 holds on today's rule, and red comes from the mutant.** No code changes, so A20 passes from the moment it is
  added. With A20 added, the selftest reads 29 arms (28 when A11 is skipped), 0 failed.
- **PR3, mutants.** `mutants_958.py` runs 19 mutants, and all 19 are killed, each failing exactly its pinned arms.
  - The new mutant, M19, makes the nearest test `<=`, so a tie goes to the later mark. It fails exactly A20: B reads MARKED,
    because the mark after it has only blanks between.
  - Three old pins widen by A20, each in place in the file that defines it:
    - M1 (no mark): both A20 rows read PRIVATE.
    - M11 (no CHECK): B reads MARKED.
    - M16 (farthest mark): A takes the mark after it, and B stands between, so A reads CHECK.
  - The other fifteen keep their pins.
    - M13 moves the end of the region after a token, and no A20 row decides by the mark after it.
    - M14 starts the region before a token at the mark's end instead of its start. A still stands inside that region, so B
      still reads CHECK.
    - A20 has no `local` mark (M8), no table (M7), and one line (M2). Its two tokens are stored commits (M10).
- **PR4, stability.** The selftest, run 10 times, reads 0 failed each time. `mutants_958.py`, run 3 times, reads 19 of 19 as
  pinned each time.
