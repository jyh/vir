# RESULTS — the scale limit closed by a sweep arm, and three notes (row 964)

The predictions are `PREDICTIONS-SHAS-964.md`, pinned in this branch's first commit (8857ff94), before the tool or any page
changed. Its addendum, for three items of the delta read of #160, is 66671874, pinned before their notes. The tool and
mutants change is 49a94d97. The dated notes are 1c75d277 (F2, F3, F4) and ca8e5b09 (D1, D2, D3). The branch is off
f22f3bcf; #160 merged as b3203616, whose tree is f22f3bcf's. The comment on #160 is issue comment 7803039812.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with `--forge`, run once with the MetaPRL arm's 24 stores and
once without them. The table is generated from the runs' printed lines and TSVs.

| rev | tool | the MetaPRL arm's stores | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | FORGE | NOWHERE | rows outside this directory | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| f22f3bcf | f22f3bcf's | with them (24) | 1,930 | 1,332 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 1,749 | 0 + 0 | 0 |
| f22f3bcf | f22f3bcf's | without them | 1,928 | 1,332 | 212 | 27 | 21 | 39 | 30 | 0 | 267 | 1,747 | 0 + 0 | 0 |
| f22f3bcf | the head's | with them (24) | 1,930 | 1,332 | 212 | 70 | 28 | 39 | 40 | 0 | 209 | 1,749 | 0 + 0 | 0 |
| f22f3bcf | the head's | without them | 1,928 | 1,332 | 212 | 27 | 21 | 39 | 30 | 0 | 267 | 1,747 | 0 + 0 | 0 |
| ca8e5b09 | the head's | with them (24) | 1,957 | 1,356 | 212 | 70 | 28 | 39 | 43 | 0 | 209 | 1,749 | 3 + 0 | 1 |
| ca8e5b09 | the head's | without them | 1,955 | 1,356 | 212 | 27 | 21 | 39 | 33 | 0 | 267 | 1,747 | 3 + 0 | 1 |
| 3ad73f05 | the head's | with them (24) | 33 | 2 | 0 | 0 | 0 | 1 | 8 | 0 | 22 | 33 | 7 + 0 | 1 |
| 3ad73f05 | the head's | without them | 33 | 2 | 0 | 0 | 0 | 1 | 3 | 0 | 27 | 33 | 3 + 0 | 1 |

The 27 new tokens at ca8e5b09 are 21 on `PREDICTIONS-SHAS-964.md` and 2 on each of `PREDICTIONS-SHAS-963.md`,
`RESULTS-SHAS-962.md` and `RESULTS-SHAS-963.md`. The 3 unknown rows are this branch's own commits, 8857ff94, 49a94d97 and
1c75d277, on line 92 of `PREDICTIONS-SHAS-964.md`; before a push they read PRIVATE. At 3ad73f05 the unknown rows are rows
that `KNOWN-SHAS.tsv` does not hold at that rev.
*(2026-12-19, row 966: line 92 is the line at ca8e5b09. 9143325a put a note above it, and at d0efa752 the three are on line 94.)*

## The predictions, scored at ca8e5b09
- **PS1 HOLDS, before the push.** The only unknown rows are the 3 above. Outside `errata/shas/`, the 1,749 TSV rows (class,
  file, line, token) equal f22f3bcf's, row for row, and the 1,747 without the stores too. Run at f22f3bcf, the head's tool
  gives a census TSV byte-equal to f22f3bcf's tool's, in both shapes. `KNOWN-SHAS.tsv` is blob-equal to f22f3bcf's. The
  census at the pushed head is the check for this page's own cites, and it is not on this page, because a page cannot cite
  its own head.
- **PS2 HOLDS.** The selftest reads 32 arms, 0 failed. `ARM A23-sweep` reads 14,625 pairs as the rule says.
- **PS3 HOLDS.** Applied to f22f3bcf's tool, M23, M24, M25 and M26 each read `SELFTEST arms=31 failed=0`, rc 0. At the head,
  each is killed and fails exactly A23.
- **PS4 HOLDS.** At the head, before any pin was widened, `mutants_962.py` read 22 killed and 13 as pinned. The nine not as
  pinned were M1, M8, M11, M14, M16, M19, M20, M21 and M22, and each failed exactly its pinned arms and A23. After
  widening, `mutants_964.py` reads 26 run, 26 killed, 26 as pinned, and `mutants_962.py` 22 of 22 as pinned, both under
  `-I`.
- **PS5 HOLDS.** Between f22f3bcf and ca8e5b09 the existing files changed are `sha_census.py`, the six `mutants_*.py` files
  named in the prediction, `PREDICTIONS-SHAS-963.md`, `RESULTS-SHAS-962.md` and `RESULTS-SHAS-963.md`. The three pages
  show 0 removed words. Each mutants file's diff is its widened pins and one docstring sentence. The files added are
  `PREDICTIONS-SHAS-964.md` and `mutants_964.py`, and this page is added after them.
- **PS6 HOLDS.** At 3ad73f05 the census reads TOKENS 33 in both shapes. The F4 table reads the same at the head.
- **PS7 HOLDS.** Comment 7803039812 on #160 carries the three body corrections (F2, F3, F5). Its body passed
  `check_pr_descriptions.py --body-file` (rc 0), a planted private path in a copy read rc 1, and it read back byte-equal
  (1,036 characters). It was posted at 10:31:26Z, one second before #160 merged (10:31:27Z), both read from the forge.
- **PS8 HOLDS.** The three pages show 0 removed words between f22f3bcf and ca8e5b09. At the head the stores read 19 clones
  and 5 linked worktrees, by the kind of `.git` and by git.

## A23, as built
| distances | what makes the two decisions read differently | pairs |
|---|---|---|
| the distance after 9 or more | a second token between the token and the mark after | 14,625 − 8 × 75 = 14,025 |
| the distance after under 9, before 9 or more | a second token between the mark before and the token | 8 × 67 = 536 |
| both under 9 | a `local <sha>` mark before the token, whose own sha is foreign to it | 8 × 8 = 64 |

Both marks are `LOCAL` except in the last row, so the distance before reaches 75 and the distance after 195. The arm reads
the distances from where it put the marks, and runs in about a quarter of a second.

## Limits
- A23 tests the comparison with two kinds of mark, `LOCAL` and `local <sha>`. A change that treats one kind of mark
  differently from another, at the same distance, is outside it.
- A23's expected class is the CLASSES rule, written into the arm. It pins which mark decides when one mark is before the
  token and one is after it; it does not check the rule. It does not reach two marks on one side of the token, the mark
  that holds the token, or the window's edge after the token. PS13 in the addendum names five changes there that pass the
  whole selftest.
  *(2026-12-18, row 966: four arms, A24 to A27, now test those three. Each of PS13's five changes fails one of them, with the
  holding mark at distance 2 as well as 20. The sentence left one out: a window of 81 characters before the token also passed
  all 32 arms, and it fails A24. `RESULTS-SHAS-966.md` has the runs.)*
- A23's pair count is checked against the window in CLASSES and the length of the arm's own mark. A longer mark in the arm
  shrinks both, and the arm still passes.
  *(2026-12-19, row 966: the check was of the number of pairs only, so a sweep that dropped pairs and repeated others passed.
  The arm now compares the pairs themselves. `RESULTS-SHAS-966.md`, its addendum, has the runs.)*
- No workflow runs the census's selftest or the mutants. Each pin is run by the author, and a reader can run it again.
- The pin-before-change order is shown by commit ancestry only.

## Addendum (2026-12-18): the read of #161
A non-author read of #161 at ef2d7ae2 gave 1 MED, 1 LOW and 1 NOTE. Addendum 2 of `PREDICTIONS-SHAS-964.md` (e016410b) is
pinned before the changes, which are 9143325a. The Limits above are edited in place, because this page is this branch's own.
- **PS9 HOLDS.** With the head's tool, 978b2ee3 reads TOKENS 40 with the MetaPRL arm's stores and 39 without them, and
  11285284 reads 43 and 41.
- **PS10 HOLDS.** The selftest reads 32 arms, 0 failed, and A23 reads 14,625 of 14,625 pairs. Applied to ef2d7ae2's tool,
  M27 and M28 each pass its 32 arms, rc 0. At the head each is killed and fails exactly A23. `mutants_964.py` reads 28 run,
  28 killed, 28 as pinned, and `mutants_962.py` 22 of 22, both under `-I`, and no older pin changed.
- **PS11 HOLDS, before the push.** At ef2d7ae2 the two tools' census TSVs are byte-equal, in both shapes. At 9143325a the
  census reads 2,004 tokens with the stores and 2,002 without them, 0 + 0 unknown, rc 0. Its 1,749 and 1,747 rows outside
  `errata/shas/` equal ef2d7ae2's, row for row, and a planted flip reads 1 + 1. The 14 new tokens are PUBLIC cites on
  `PREDICTIONS-SHAS-964.md`.
- **PS12 HOLDS.** At 9143325a the three pages show 0 removed words against b3203616, and the files changed and added are
  the same thirteen as at ef2d7ae2.
- **PS13 HOLDS.** Each of the five changes passes all 32 arms at 9143325a. Two controls ran beside them: no change passes,
  and a tie given to the mark after fails A20, A21 and A23.
- After these runs, docstrings were corrected, and no code. `mutants_955.py` and `mutants_962.py` say that `mutants_964.py`
  adds six mutants, not four. Three reasons why A23 fails an old mutant were wrong or too wide: M1's in `mutants_955.py`
  (it still finds a `LOCAL` mark, so A23 misses 36 pairs, not all), M16's in `mutants_957.py` (the 75 ties have no far
  mark) and M20's in `mutants_959.py` (it misses 67 of the 75 ties).
  *(2026-12-19, row 966: the subject of the last of those commits, d0efa752, ends "docstrings only". It also changed this page,
  by the lines above.)*
