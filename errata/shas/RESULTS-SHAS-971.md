# RESULTS — the run at distance 20, and A24's comment (row 971)

The predictions are `PREDICTIONS-SHAS-971.md`, pinned before `mutants_971.py` existed and before the tool changed. This page scores
them. It answers two notes of a non-author read of #165: F2 (a run the pages pointed to and did not have) and F4 (a comment wider than
its arms).

## The predictions, scored
- **PS971-1 HOLDS.** `mutants_971.py` reads 40 run, 40 killed, 40 as pinned, in 68 seconds. M40 fails exactly A27-holding-mark:
  `MUTANT M40-holding-mark-at-20  rc=1  failed=['A27-holding-mark']  pinned=['A27-holding-mark']  KILLED  AS PINNED`.
- **PS971-2 is FALSE as worded, and holds on what it meant.** The selftest's output is not byte-equal from one run to the next, with or
  without the change: its arms print the shas of the scratch commits it makes, and those differ on every run (two runs of the changed
  tool differ in 19 of 37 lines, every one a scratch sha). With the quoted 7-to-40-digit shas masked, the output before the change, after
  it, and after it again are byte-equal: 36 arms, 0 failed. `mutants_966.py` still reads 39 run, 39 killed, 39 as pinned. The pin
  should have said "equal but for the scratch commits' shas"; it was written without running the selftest twice.
- **PS971-3** is scored at the pushed head, by the census.

## What changed
- `mutants_971.py`: row 966's thirty-nine mutants and M40, which counts the mark that holds the token at distance 20, where M35 counts
  it at 2.
- `sha_census.py`: the comment above A24 to A27 now says that the second token is in A25 to A27, and that A24's units hold one token
  and one mark, so a wrong edge reads MARKED where the rule reads no class, or the reverse. No code changed.
- A dated addendum on `RESULTS-SHAS-966.md` holds M40's line, so the pointer on `RESULTS-SHAS-964.md` finds the run at 20; a dated note
  on `PREDICTIONS-SHAS-966.md` narrows its paragraph as the comment is narrowed. No words were removed.

## Limits
- M40 is one more distance, as the note claimed one; 20 is not shown to be the only other distance that matters.
- No non-author read of this row yet.
