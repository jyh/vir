# PREDICTIONS — three dated notes from the read of #157 (row 963), pinned before any page changes

Pinned 2026-12-16 on branch row963, off 3c25d604 (the head of jyh/vir#157 that was read), before any page is edited. The
row comes from the non-author read of #157 at 3c25d604: 0 HIGH, 0 MED, 1 LOW, 2 NOTE. This row takes all three. No tool
changes.

## What will be built
- **LOW 1 (the read's W1): a dated note corrects a dated note.** Row 962 put a dated note on `PREDICTIONS-SHAS-959.md`, after
  its NOTE 1 bullet. It says "Only `mutants_956.py` to `mutants_958.py` import the file before them". That is false as
  written: `mutants_959.py` imports `mutants_958.py`, and `mutants_962.py` imports `mutants_959.py`. Read before this pin,
  from each entry file's import lines at 3c25d604:
  - `mutants_955.py` imports no sibling;
  - `mutants_956.py` imports `mutants_955`; `mutants_957.py` imports `mutants_955` and `mutants_956`; `mutants_958.py`
    imports `mutants_955` and `mutants_957`;
  - `mutants_959.py` imports `mutants_955` and `mutants_958`, and `mutants_962.py` imports `mutants_955` and `mutants_959`.
    Each of these two puts its own directory on the import path first.
  What changes:
  - A second dated note goes after the first. The narrower claim is true: of `mutants_955.py` to `mutants_958.py`, only the
    last three import the file before them, and only those three die under `-I`. No words on the page change.
  - The sentence's copies, from a search of every tracked text file at 3c25d604, flattened and case-folded, plus #157's title
    and body: "only `mutants_956.py` to `mutants_958.py` import" occurs once, on that page, and 0 times in the body. Its kin
    ("import the file before", "imports the one before", "imports the file before", "the file before them") occur on that
    page and in five other files: `mutants_959.py`, `mutants_962.py`, `RESULTS-SHAS-959.md`, `RESULTS-SHAS-962.md` and
    `PREDICTIONS-SHAS-962.md`. Each was read in context: the two docstrings say "Of the older entry files"; the three pages
    say which files die under `-I`, or that the old sentence fails for `mutants_955.py`. All of them are true, so only the
    one note is corrected.
- **NOTE 1 (W2): two scale shapes are named in a limit.** `RESULTS-SHAS-962.md`'s Limits say that "a shift that grows with
  the distance (a scale, not a constant) has no arm of its own." The read found two such shapes that pass all 31 arms:
  - X1 scales the distance after a token by 21/20, rounding down.
  - X2 halves both distances, rounding down.
  Measured before this pin at 3c25d604, with each change applied to a copy of the tool:
  - Each is live. On a crafted line, token A is 21 characters from the mark before it and 20 from the mark after it (X1), or
    13 and 12 (X2), and B stands between A and the mark after. The unchanged tool reads A as CHECK. Each shape makes the
    two distances equal, so the mark before decides, and A reads MARKED.
  - Each survives `mutants_955.main`: the selftest reads rc 0 with no arm failed.
  - The census TSV under each is byte-equal to the unchanged tool's (1,879 rows, rc 0).
  A dated sentence after the limit names both shapes and these three facts. No arm is added: any finite set of arms leaves
  a family of scales unpinned, so the limit is stated, not closed.
  *(2026-12-17, row 964: that holds only for a scale that changes no class on any line. A mark counts only within 80
  characters before the token or 200 after it, so the distance before is at most 75 and the distance after at most 195,
  and one arm can test every pair. Arm A23 does, and each of the two shapes, and two more scales, fails it.
  `RESULTS-SHAS-964.md` has the runs. Found by a non-author read of #160, its NOTE F2.)*
- **NOTE 2 (W3): the token count depends on the stores.** The read ran the census offline, without the MetaPRL arm's stores.
  It found 2 fewer tokens at every rev: 1,877 at 3c25d604, 1,853 at cd8edbba, and 1,747 outside rows. Measured before this
  pin, in the run shape of `RESULTS-SHAS-955.md` ("The run"), with `--forge`, once with the 48 stores and once without them:
  | rev | with the stores | without them | the rows only the first has |
  |---|---|---|---|
  | cd8edbba | 1,855 tokens, rc 0 | 1,853 tokens, rc 0 | `RESULTS-3.md` lines 43 and 78, both MARKED |
  | 3c25d604 | 1,879 tokens, rc 0 | 1,877 tokens, rc 0 | the same two |
  Both tokens are all-digit commit ids of the MetaPRL arm's tools repository, which has no public copy. The census counts
  an all-digit token only where a store resolves it, as `RESULTS-SHAS-955.md` says in its 12-10 note. Without the stores,
  MARKED, CHECK and PRIVATE also read lower and NOWHERE higher (at 3c25d604: 27, 21, 30 and 267, against 70, 28, 40 and
  209). That is the PRIVATE/NOWHERE split the same page calls the author's. A dated sentence after `RESULTS-SHAS-962.md`'s
  run table says this.
  *(2026-12-17, row 963: "the 48 stores" is false: there are 24, one git clone each. The run passed each store to the
  census as two arguments, `--private` and its path, and printed the number of arguments, 48. No count in the table above
  changes: those runs used the 24 stores. Found by a non-author read of #160, its MED F1.)*
  *(2026-12-17, row 964: "one git clone each" in the note above is false: 19 of the 24 stores are clones and 5 are linked
  worktrees. As a count of stores, 24 stands. Found by a non-author read of #160's delta, its LOW.)*
  *(2026-12-17, row 964: "2 fewer tokens at every rev" means the two revs named after it, not every rev. At 3ad73f05,
  before the two cites entered `RESULTS-3.md` (at 978b2ee3 and 11285284), the census reads TOKENS 33 with the stores
  and 33 without them. Found by a non-author read of #160, its NOTE F3.)*
- **The record:** this page and `RESULTS-SHAS-963.md`. The tool does not change, so its docstring gets no STATUS row note.

## Predictions
- **PR1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows once the
  branch is pushed. Outside `errata/shas/`, the 1,749 TSV rows (class, file, line, token) equal 3c25d604's, row for row,
  because no page outside this directory changes. Before the push, the only unknown rows are this branch's own commit shas
  on its own pages. `KNOWN-SHAS.tsv` keeps its 33 keys and 68 cites. Measured at 3c25d604 before this pin: rc 0, FILES 160,
  TOKENS 1,879, PUBLIC 1,281, MAPPED 212, MARKED 70, CHECK 28, HASH 39, PRIVATE 40, FORGE 0, NOWHERE 209, 0 + 0 unknown.
- **PR2, no tool changes.** At the head, `sha_census.py`, every `mutants_*.py` and `KNOWN-SHAS.tsv` are blob-equal to
  3c25d604's. The selftest reads 31 arms, 0 failed, and `mutants_962.py` reads 22 of 22 as pinned.
- **PR3, by route.** Between 3c25d604 and the head, only two existing files change: `PREDICTIONS-SHAS-959.md` and
  `RESULTS-SHAS-962.md`. `git diff --word-diff=porcelain` shows 0 removed words in each. Every change is an insertion.
- **PR4, the two notes hold at the head.** Re-run at the head, the two shapes each still survive the selftest, and each
  still gives a census TSV byte-equal to the unchanged tool's. Without the stores, the census still reads 2 fewer tokens,
  from the same two rows.

## Addendum (2026-12-17): the store count, pinned before `RESULTS-SHAS-963.md` changes
A non-author read of #160 at 5cf5fdd6 found one MED (F1): the store count is 24, not 48, on this page (the dated note under
NOTE 2), in three cells of `RESULTS-SHAS-963.md`'s run table and in the PR body. Its four NOTES go to the next row. This
addendum and that note are one commit, before `RESULTS-SHAS-963.md` changes.
- **PF1, the count.** Each run printed 48, the length of an argument list that holds two items per store, so each run used
  24 stores. Measured before this pin: 24 store directories hold a `.git`; the run's argument list for them has 48 items, 24
  of them `--private`.
- **PF2, by route.** Between 5cf5fdd6 and the branch's head, only this page and `RESULTS-SHAS-963.md` change. This page has
  0 removed words by `git diff --word-diff=porcelain`. `RESULTS-SHAS-963.md` has exactly 3 removed words, the three `(48)`
  cells of its run table, each replaced by `(24)`. Every other change on either page is an insertion.
- **PF3, the table is generated.** The run table, generated again from the same runs' printed lines and TSVs with the
  store count derived from the printed number, equals the page's table except for those three cells.
  *(2026-12-17, row 964: PF3 was measured before this pin: the table had already been generated again when the pin was
  written. Found by a non-author read of #160's delta, its first NOTE.)*
- **PF4, nothing else moves.** At the head, the tool, the six `mutants_*.py` files and `KNOWN-SHAS.tsv` are blob-equal to
  5cf5fdd6's. Once the head is pushed, the census reads rc 0 with 0 unknown rows, and its 1,749 TSV rows outside
  `errata/shas/` equal 5cf5fdd6's, row for row.
- **The PR body is not edited.** The forge keeps a body's first revision, so the correction goes in a PR comment.
