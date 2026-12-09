# PREDICTIONS — two census arms (row 956), pinned before the tool changes

Pinned 2026-12-09 on branch row956, off row955's head e93f5bbd (jyh/vir#152), before `sha_census.py` is edited. The row comes
from the non-author read of #152 (its LOW 1 and NOTE 2), which offered both arms as options. `RESULTS-SHAS-955.md`'s LIMITS
paragraph and its Addendum 1 say what each arm closes.

## The two arms, as they will be built
- **CHECK.** Today a token reads MARKED when any mark phrase is in its window (80 characters before, 200 after, in its unit).
  The new rule takes the mark nearest the token in that window. If another commit-shaped token stands between the token and
  that mark, the token reads CHECK, not MARKED. "Commit-shaped" uses the census's own TOKEN rule: 7 to 40 hex characters with
  a digit, not all digits, and different from the token. A CHECK token that is no commit in any store reads NOWHERE, as a
  MARKED one does. A CHECK row fails the run unless `KNOWN-SHAS.tsv` names its (file, token): each CHECK row is read by eye
  and labelled, as each PRIVATE row is.
- **COUNT.** Each `KNOWN-SHAS.tsv` row gains a fourth column: how many PRIVATE or CHECK rows its (file, token) has at the rev.
  When the census finds a different number, every row of that key reads UNKNOWN. A row without the column reads UNKNOWN too.
  The counts at the head are derived from the census TSV by script, never typed.

## Predictions
Counts are of the census TSV's rows. "Outside" means rows whose file is outside `errata/shas/`.
- **PC1.** At e93f5bbd, the new tool reads 27 CHECK rows outside. That is the read's 29 at 0eb51a49 minus the two that #152
  fixed. MARKED outside falls from 94 to 67. PUBLIC 1,155, MAPPED 212, HASH 39, PRIVATE 40 and NOWHERE 209 outside do not
  move.
- **PC2.** In this directory's own pages at e93f5bbd, 1 row reads CHECK: Addendum 1's first cite in its LOW 1 bullet, where
  a second sha stands between that cite and the shared mark. The other 3 MARKED rows stay MARKED.
- **PC3.** The hand read of the CHECK rows finds each one to be a list or a pair that shares one mark meant for all of it. It
  finds 0 cites whose mark was meant only for another cite.
- **PC4.** At this branch's head, with the counts and the CHECK labels in `KNOWN-SHAS.tsv`, the census reads rc 0 with 0
  unknown rows. With `KNOWN-SHAS.tsv` emptied it reads rc 1 with 40 + 28 = 68 unknown rows.
- **PC5.** The NOTE 2 plant (a second unmarked cite of the tools sha as a new last paragraph of the l4 frame file), on this
  branch's head, reads rc 1 with 3 unknown rows: the key's two rows on line 46 and the planted one. Under row 955's tool the
  plant read rc 0.
- **PC6.** The selftest gains 5 arms (a CHECK token, a two-cite file, and three KNOWN arms: count equal, count short, CHECK
  unlabelled), so 20 arms with 0 failed. `mutants_956.py` adds 2 mutants to row 955's 10: no CHECK fails exactly the CHECK
  token arm and the CHECK-unlabelled arm, and an ignored count fails exactly the count-short arm. 12 of 12 are killed as pinned.
