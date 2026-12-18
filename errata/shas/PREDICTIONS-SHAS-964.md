# PREDICTIONS — the scale limit closed by a sweep arm, and three notes (row 964), pinned before the tool changes

Pinned 2026-12-17 on branch row964, off f22f3bcf (the head of jyh/vir#160 after its MED was taken), before `sha_census.py`
or any page is edited. The row comes from the non-author read of #160 at 5cf5fdd6: 0 HIGH, 1 MED, 0 LOW, 4 NOTE. Row 963
took the MED on #160's branch. This row takes the four NOTES.

## What will be built
- **NOTE F2: the scale limit is closed by an arm.** Three pages say a scale cannot be pinned by an arm:
  `PREDICTIONS-SHAS-963.md` ("any finite set of arms leaves a family of scales unpinned, so the limit is stated, not
  closed"), `RESULTS-SHAS-963.md`'s Limits ("A scale has no arm of its own, and these two are named, not closed") and
  `RESULTS-SHAS-962.md`'s Limits ("A shift that grows with the distance (a scale, not a constant) has no arm of its own").
  The read found that the first holds only for scales that change no class on any line. A mark counts only when it lies
  whole within 80 characters before the token or 200 after it, and the shortest mark, `LOCAL`, has 5 characters. So the
  distance to the mark before is at most 75 and the distance to the mark after at most 195. The rule is a function of
  those pairs, and there are finitely many, so one arm can test them all. Measured before this pin, at f22f3bcf:
  - The read's own check: a scale of the distance after by 75/74 changes the decision at one pair with a distance before of
    at most 75, (75, 74). A scale of 101/100 changes it at none.
  - A sweep over every pair, the distance before from 1 to 75 and the distance after from 1 to 195 (14,625 pairs), run
    through the unchanged `mark_class` in a copy of the arm's code. Every pair reads as the rule says, in 0.25 s. Each
    unit has a mark before the token, a mark after it, and something that makes the two possible decisions read
    differently. That is a second token between the token and the mark after when the distance after is at least 9; else
    a second token between the mark before and the token when the distance before is at least 9; else a `local <sha>`
    mark before the token, whose own sha is foreign to it. Each unit's two distances are read back from the unit, not
    typed. The filler is `-`: after a capital `LOCAL`, a space and a hex token would match `local <sha>`, which ignores
    case.
  What changes:
  - The selftest gains arm A23, the sweep, which runs after the other arms. It prints one line, `ARM A23-sweep`, with the
    number of pairs that read as the rule says and the first that does not. The rule is the one in CLASSES: the nearer
    mark decides, and on a tie the mark before. The arm reads each unit's distances from where it put the marks, not
    through `MARK`, so a mutant of `MARK` cannot break the arm. A raise inside `mark_class` counts as a miss.
  - `mutants_964.py` runs row 962's twenty-two mutants and four more. M23 scales the distance after by 21/20 (X1). M24
    halves both distances (X2), in the comparison. M25 scales the distance after by 75/74, and M26 the distance before by
    76/75. Each rounds down.
  - The old mutants whose change reaches A23 have their pins widened in place, in the file that defines each, and that
    file's docstring says so, as rows 957-962 did.
  - A dated note after each of the three sentences says A23 closes the limit at this row.
  - The census docstring's row history and `mark_class`'s docstring name A23. The selftest's docstring says A23 calls
    `mark_class` on crafted units, not on files.
- **NOTE F3: "every rev reads 2 fewer tokens" holds at the revs the pages name, not at every rev.** Measured before this pin
  with this tool at 3ad73f05, in the run shape of `RESULTS-SHAS-955.md` ("The run"): TOKENS 33 with the MetaPRL arm's 24
  stores and 33 without them (rc 1 in both: 7 and 3 PRIVATE rows that `KNOWN-SHAS.tsv` does not hold at that rev). The two
  cites only the stores give, `RESULTS-3.md` lines 43 and 78, entered that file at
  978b2ee3. At 3ad73f05 neither cite is in it. A dated note after the sentence on `RESULTS-SHAS-962.md` says this. A
  second note goes on `PREDICTIONS-SHAS-963.md`, whose "2 fewer tokens at every rev" means the two revs it names.
  *(2026-12-18: "entered that file at 978b2ee3" holds for the cite now on line 43 only. The cite now on line 78 entered at
  11285284. Found by a non-author read of #161, its MED F1.)*
- **NOTE F4: the W2 sentence leaves out the second token.** `RESULTS-SHAS-962.md`'s row-963 note says a token "21 and 20,
  or 13 and 12, characters from its two marks reads CHECK unchanged and MARKED under the scale". Measured before this pin
  with `not public` marks, each scale in a copy of the tool:
  | distances (before, after) | second token between the token and the mark after | unchanged | X1 | X2 |
  |---|---|---|---|---|
  | (21, 20) | yes | CHECK | MARKED | MARKED |
  | (21, 20) | no | MARKED | MARKED | MARKED |
  | (13, 12) | yes | CHECK | CHECK | MARKED |
  | (13, 12) | no | MARKED | MARKED | MARKED |
  So the second token is needed, 21 and 13 are the distances before, and X1 changes only the (21, 20) line.
  `PREDICTIONS-SHAS-963.md` already gives the layout. A dated note after the sentence says all three.
- **NOTE F5, and the body's copies of F2 and F3.** #160's body says the kin sentences of row 963's W1 are each true, and
  `RESULTS-SHAS-959.md` line 57 is true only with the row-962 note beside it. The body also carries the F2 sentence and
  the F3 sentence. A body is not edited (the forge keeps its first revision), so one comment on #160 corrects all three.
- **Copies (the census for each sentence, flattened and case-folded, at f22f3bcf, over 2,842 tracked text files and the
  titles, bodies and comments of #157 and #160).** F2: the three pages above, #160's body, and #157's body. #157's
  body was true when it merged, and A23 is later, so it is left as it is. F3: the two pages above and #160's body. F5:
  #160's body only. Each page copy gets a dated note; no words change.
- **The record:** this page and `RESULTS-SHAS-964.md`.

## Predictions
- **PS1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows once the
  branch is pushed. Before the push, the only unknown rows are this branch's own commit shas on its own pages. Its 1,749
  TSV rows outside `errata/shas/` (class, file, line, token) equal f22f3bcf's, row for row. Run at f22f3bcf, the changed
  tool's census TSV is byte-equal to the unchanged tool's, because only the selftest and docstrings change.
  `KNOWN-SHAS.tsv` is blob-equal to f22f3bcf's.
- **PS2, the arm.** At the head the selftest reads 32 arms, 0 failed. A23 reads 14,625 pairs as the rule says.
- **PS3, the four new mutants.** Each one, applied to f22f3bcf's tool, passes all 31 of its arms. At the head, each is
  killed and fails exactly A23.
- **PS4, the old mutants.** At the head, before any pin is widened, `mutants_962.py` reads 22 killed and 13 as pinned. Nine
  fail their pinned arms and A23, exactly: M1, M8, M11, M14, M16, M19, M20, M21 and M22. Each changes how a mark is found,
  where it reaches, or which mark decides. The other thirteen do not touch `mark_class` or its marks, or change it only
  where the sweep's units do not reach. After widening, `mutants_964.py` reads 26 run, 26 killed, 26 as pinned, and
  `mutants_962.py` reads 22 of 22 as pinned.
- **PS5, by route.** Between f22f3bcf and the head, the existing files changed are `sha_census.py`, the six `mutants_*.py`
  files (`mutants_955.py`, `mutants_956.py`, `mutants_957.py`, `mutants_958.py`, `mutants_959.py`, `mutants_962.py`),
  `PREDICTIONS-SHAS-963.md`, `RESULTS-SHAS-962.md` and `RESULTS-SHAS-963.md`. The three pages show 0 removed words by
  `git diff --word-diff=porcelain`. Each mutants file changes only in its widened pins and one docstring sentence. Added:
  this page, `mutants_964.py` and `RESULTS-SHAS-964.md`.
- **PS6, the notes hold at the head.** Re-run at the head, the census at 3ad73f05 reads TOKENS 33 in both shapes, and the
  F4 table reads the same.
- **PS7, the comment.** One comment on #160 carries the three body corrections. Its body passes
  `check_pr_descriptions.py --body-file`, a planted private path in a copy reads rc 1, and it reads back byte-equal from
  the forge.

## Addendum (2026-12-17): three more items from the delta read of #160, pinned before their notes
A non-author read of #160's delta (5cf5fdd6 to f22f3bcf) gave CONCUR with 1 LOW and 2 NOTES, after this page's first pin
(8857ff94) and the commits after it (49a94d97, 1c75d277). The read asked that the LOW go in this row as a dated note. This
row takes all three. This addendum is one commit, before their notes.
- **LOW D1: "one git clone each" is false.** The row-963 note under NOTE 2 of `PREDICTIONS-SHAS-963.md` says the 24 stores
  are "one git clone each". Measured before this addendum, two ways: 19 stores have a `.git` directory and 5 a `.git`
  file, and by git, 19 are main checkouts and 5 are linked worktrees (each one's git directory is not its common
  directory). So 19 are clones and 5 are linked worktrees. As a count of stores, 24 is right, and no count moves. The
  phrase occurs once in the tree, on that page, and not in #160's body or comment. A dated note after that note says so.
- **NOTE D2: PF3 was measured before it was pinned.** The table that PF3 of `PREDICTIONS-SHAS-963.md` predicts had already
  been regenerated when the pin was written, and the pin does not say so. A dated note after PF3 says so.
- **NOTE D3: "pushed once" is stale.** The last Limit of `RESULTS-SHAS-963.md` says "the branch is pushed once, with all
  its commits". #160's branch was pushed twice: 837cd4f3 and f22f3bcf were committed after the PR opened. The page's
  addendum says so, and the Limit does not. A dated note after the Limit says so. The same sentence is on
  `RESULTS-SHAS-959.md` and `RESULTS-SHAS-962.md`, about their own branches. #156 and #157 show no commit after they
  opened and no force-push, so those two stand.
- **PS8, the three notes.** Each of the three pages shows 0 removed words between f22f3bcf and the head. Re-run at the head,
  the store kinds read 19 and 5 by both methods.

## Addendum 2 (2026-12-18): three findings of the read of #161, pinned before their changes
A non-author read of #161 at ef2d7ae2 gave 0 HIGH, 1 MED, 1 LOW and 1 NOTE. This row takes all three on #161's branch. This
addendum is one commit, before their changes.
- **MED F1: "entered that file at 978b2ee3" is false for one of the two cites.** Measured before this addendum, by the
  count in `RESULTS-3.md` at each commit and by `git log -S`: the cite now on line 43 entered at 978b2ee3, and the cite now
  on line 78 at 11285284, a later commit, and not before it. At 978b2ee3 the page has 71 lines. The false words are in three
  places: the F3 notes on `PREDICTIONS-SHAS-963.md` and `RESULTS-SHAS-962.md`, and this page's NOTE F3. #160's comment and
  #161's body name no entry commit. The two notes are this branch's own lines, so their parenthesis becomes "(at 978b2ee3
  and 11285284)" in place. This page's words stay, with a dated note after them.
- **LOW F2: A23 does not check its own pair count.** Its `ok` compares the pairs that read as the rule says with the pairs
  the loops reached, so a loop that reaches fewer pairs still passes. The arm will also compare both with the window's own
  product, 80 less the mark's length times 200 less the mark's length. `mutants_964.py` gains two mutants of the selftest
  itself: M27 cuts the distance after to 79, and M28 skips the ties.
- **NOTE F3: "It pins `mark_class` to that rule" says more than A23 does.** A23 pins which mark decides when one mark is
  before the token and one is after it. The Limit on `RESULTS-SHAS-964.md`, which is this branch's own page, becomes the
  narrower sentence, and it names what A23 does not reach. `mark_class`'s docstring says "one mark before and one after".
  #161's body carries the sentence too. A body is not edited, so a comment on #161 corrects it.
- **PS9, the entry commits.** With the head's tool, in the run shape above, the census at 978b2ee3 reads 1 token more with
  the stores than without them, and at 11285284 it reads 2 more.
- **PS10, the arm and its mutants.** The selftest reads 32 arms, 0 failed, and A23 14,625 pairs. M27 and M28, each applied to
  ef2d7ae2's tool, pass its 32 arms. At the head each is killed and fails exactly A23. No older pin changes:
  `mutants_964.py` reads 28 run, 28 killed, 28 as pinned, and `mutants_962.py` 22 of 22.
- **PS11, the census does not move.** Run at ef2d7ae2, the head's tool gives a census TSV byte-equal to ef2d7ae2's tool's, in
  both shapes. Outside `errata/shas/`, the head's rows equal ef2d7ae2's, row for row. After the push the census at the
  head reads rc 0 with 0 unknown rows.
- **PS12, by route.** Between b3203616 and the head, the three pages the notes are on still show 0 removed words, and the
  files changed and added are the same thirteen as at ef2d7ae2.
- **PS13, the limit is real.** Each of five changes to the tool passes all 32 arms at the head: a window of 100 characters
  after the token, one of 199, the later of two marks after the token deciding, the farther of two marks before it deciding,
  and the mark that holds the token counted at distance 20. The read found all five at ef2d7ae2.
