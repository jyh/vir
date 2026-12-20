# PREDICTIONS — the run at distance 20, and A24's comment (row 971)

Pinned 2026-12-19, off master, before `mutants_971.py` exists and before any line of the tool changes.

**Why.** A non-author read of #165 left two notes for a later pull request. F2: the dated note on `RESULTS-SHAS-964.md` says that each
of PS13's changes fails an arm "with the holding mark at distance 2 as well as 20", and sends the reader to `RESULTS-SHAS-966.md` for
the runs; that page has a run at 2 (M35) and none at 20. The reader ran it and found it true: A27 alone. F4: the comment above the
arms A24 to A27, and the paragraph of `PREDICTIONS-SHAS-966.md` that it repeats, say that "the second token stands where only the
wrong decision sees it"; A24's four units hold no second token.

## What will be built
- `mutants_971.py`: the thirty-nine mutants of `mutants_966.py` and one more, M40, which counts the mark that holds the token at
  distance 20 where M35 counts it at 2. Run as `mutants_966.py` is.
- The comment above A24 to A27 in `sha_census.py` says which arms the second token is in, and how A24 tells a wrong edge without one.
  No code changes.
- A dated addendum on `RESULTS-SHAS-966.md` with M40's line, so that the pointer on `RESULTS-SHAS-964.md` finds the run; a dated
  note on `PREDICTIONS-SHAS-966.md` beside the paragraph. No words of either page are removed.

## Known when this was pinned
At master: the selftest reads 36 arms, 0 failed; `mutants_966.py` reads 39 run, 39 killed, 39 as pinned, M35 failing exactly
A27-holding-mark, in 76 seconds. The reader's run of the change at 20 (A27 alone).

## Predictions
- **PS971-1.** `mutants_971.py` reads 40 run, 40 killed, 40 as pinned, and M40 fails exactly A27-holding-mark.
- **PS971-2.** After the comment changes, the selftest's output is byte-equal to its output before, and `mutants_966.py` still reads
  39 of 39 as pinned.
- **PS971-3.** At the pushed head the census reads rc 0, with 0 unknown tokens in both of its shapes.

**Not claimed.** That 20 is the only other distance that matters: M40 is one more point, as the note claimed one.
