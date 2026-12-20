# PREDICTIONS — four arms for what the sweep does not reach (row 966), pinned before the tool changes

Pinned 2026-12-18 on branch row966, off d16d1950 (row 964's branch, jyh/vir#161), before `sha_census.py` is edited. The row
comes from the non-author read of #161 at ef2d7ae2, its NOTE F3: arm A23 tests one mark before the token against one mark
after it, and five changes to the tool outside that pass the whole selftest (`RESULTS-SHAS-964.md`, PS13).

## What will be built
Four arms, each on crafted units through `mark_class`, as A23 is. Every expected class is the CLASSES rule's. The second
token stands where only the wrong decision would see it, so a wrong decision reads CHECK where the rule reads MARKED.
*(2026-12-19, row 971, after #165's read, its NOTE F4: the second token is in A25 to A27. A24's units hold one token and one mark, as
the table says, and a wrong edge reads MARKED where the rule reads no class, or the reverse. `RESULTS-SHAS-971.md`.)*

| arm | the unit | the rule reads |
|---|---|---|
| A24-window-edges | one `LOCAL` mark and no other, at four distances: before at 75 and 76, after at 195 and 196 | MARKED, no class, MARKED, no class |
| A25-two-after | the token, a mark, a second token, a mark | MARKED: the nearer mark after decides |
| A26-two-before | a mark, a second token, a mark, the token | MARKED: the nearer mark before decides |
| A27-holding-mark | `local <sha>` holding the token, then `local <sha>` holding a second token, one blank between | MARKED: the mark that holds the token is at distance 0 |

- The window is the one CLASSES states, 80 before and 200 after, less the 5 characters of `LOCAL`. The arms do not read
  `MARKWIN`.
- Each arm prints one line. A raise inside `mark_class` is a miss, as in A23.
- `mutants_966.py` runs row 964's twenty-eight mutants and seven more. The window after the token becomes 100 (M29), 199
  (M30) and 201 (M31), and the window before it 81 (M32). M33 lets the later of two marks after decide, M34 the farther of
  two marks before, and M35 counts the mark that holds the token at distance 2.
- The holding mark at distance 1 is not a mutant. A mark after the token can be no nearer than 1, a tie goes to the mark read
  first, and a whole mark before a holding mark is at least 7 away. So distance 1 changes no class.
- A window before the token of 79 is not a new mutant: A23 has a pair at distance 75, which that window cuts.
- The old mutants whose change reaches the new arms have their pins widened in place, in the file that defines each, and
  that file's docstring says so.
- A dated note after the Limit on `RESULTS-SHAS-964.md` that names what A23 does not reach.
- The census docstring's row history and `mark_class`'s docstring name the four arms.
- **The record:** this page and `RESULTS-SHAS-966.md`.

## Predictions
- **PT1, the arms.** With no change to the rule, the selftest reads 36 arms, 0 failed.
- **PT2, the seven new mutants.** Each one, applied to d16d1950's tool, passes all 32 of its arms. At the head each is killed
  and fails exactly one arm: M29, M30, M31 and M32 fail A24; M33 fails A25; M34 fails A26; M35 fails A27. For M29, M30, M33
  and M34 the first half is already measured (PS13). M31, M32 and M35 at distance 2 are not.
- **PT3, the old mutants.** Read from their definitions, not run: before any pin is widened, `mutants_964.py` reads 28
  killed and 24 as pinned. Four fail their pinned arms and these more, exactly: M1 (no mark) A24, A25, A26 and A27; M6 (the
  window after at 100,000) A24; M8 (no `local <sha>` mark) A27; M16 (the farthest mark) A25, A26 and A27. After widening,
  `mutants_966.py` reads 35 run, 35 killed, 35 as pinned, and `mutants_964.py` 28 of 28.
- **PT4, the census does not move.** Run at d16d1950, the head's tool gives a census TSV byte-equal to d16d1950's tool's, with
  the MetaPRL arm's stores and without them. `KNOWN-SHAS.tsv` is blob-equal. Once the branch is pushed, the census at the
  head reads rc 0 with 0 unknown rows.
- **PT5, by route.** Between d16d1950 and the head, the existing files changed are `sha_census.py`, the mutants files that
  define M1, M6, M8 and M16 (`mutants_955.py` and `mutants_957.py`), and `RESULTS-SHAS-964.md`, which shows 0 removed
  words. Added: this page, `mutants_966.py` and `RESULTS-SHAS-966.md`.

## What this leaves
Three marks in one window are not tested, nor a mark cut by the window's edge. No workflow runs the selftest.

## Addendum (2026-12-18): one miss, and one more mutant, pinned before it is run
- **PT3 is FALSE on M1.** The first run, before any pin was widened, read 28 killed and 24 as pinned, and M6, M8 and M16 failed
  the arms predicted. M1 failed A27 only, not A24, A25 and A26. Its name says "no mark", but its change removes only the
  phrases that ignore case, and `LOCAL` in capitals is still found. Those three arms use `LOCAL`. So M1's pin is widened
  by A27 only.
- **No mutant removes `LOCAL`.** `mutants_966.py` gains M36, which drops it from the marks. Predicted, not run: at the head
  M36 fails exactly A23, A24, A25 and A26, so `mutants_966.py` reads 36 run, 36 killed, 36 as pinned. Applied to
  b3203616's tool, before A23, it passes all 31 arms.

## Addendum 2 (2026-12-19): arm A23 compares the pairs, pinned before it changes
Two non-author reads of #161 at d0efa752 found the same gap, after this page was pinned. A23 compares how many pairs it
reached with how many the window holds. It does not compare the pairs themselves, so a sweep that drops some pairs and
repeats others passes, and its comment ("a sweep that skips a pair fails") says more than the check does. The branch now
takes in master c4c2ddc7, at 169d58e5; the tool before this change is the one there.

**The change.** A23 collects the pairs it reaches, each read from the unit, and compares that set with the window's own,
written a second time from the window in CLASSES. The check that every pair reads as the rule says stays. The comment says
what is compared. The rule and the other arms do not change. `mutants_966.py` gains three mutants of the arm:
- M37 runs the distance after from 2 to 196 and not from 1 to 195. The 75 pairs at distance 1 are dropped, and the count is equal.
- M38 uses the distance before 1 for every row of the sweep. The count is equal.
- M39 visits (75, 73) twice and (75, 74) never. (75, 74) is the one pair that M25 changes.

**Predicted:**
- **PT6.** Applied to 169d58e5's tool, M37, M38 and M39 each pass all 36 arms. The two reads measured all three on d0efa752's
  tool, which has 32 arms; on this tool they are not run. At the head each is killed and fails exactly A23.
- **PT7.** M25 and M39 applied together to 169d58e5's tool pass all 36 arms, so a wrong rule goes through. At the head they
  fail exactly A23.
- **PT8.** No older pin changes. The selftest reads 36 arms, 0 failed, with A23 at 14,625 pairs. `mutants_966.py` reads 39
  run, 39 killed, 39 as pinned, and `mutants_964.py` 28 of 28.
- **PT9.** Run at 169d58e5, the head's tool gives a census TSV byte-equal to 169d58e5's tool's, with the MetaPRL arm's stores
  and without them. `KNOWN-SHAS.tsv` is blob-equal.
- **PT10.** Between 169d58e5 and the head the files changed are `sha_census.py`, `mutants_966.py`, this page,
  `RESULTS-SHAS-966.md` and `RESULTS-SHAS-964.md`. None is added. `RESULTS-SHAS-964.md` gains dated lines only: 0 removed
  words against c4c2ddc7.
