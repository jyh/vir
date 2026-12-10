# PREDICTIONS — a fourth mark shape, five arm gaps and a parse (row 957), pinned before the tool changes

Pinned 2026-12-09 on branch row957, off row956's head c76a451f (jyh/vir#153), before `sha_census.py` is edited. The row
comes from the non-author read of #153: its LOW 1, LOW 2, NOTE 3 and NOTE 4. Its NOTES 1 and 2 are limits that
`RESULTS-SHAS-956.md` already states, so this row does not change them.

## What will be built
- **LOW 1: a `local <sha>` mark names its own commit.** Today the foreign-token test looks only at the text between a token
  and its nearest mark. In `see A and local B`, B sits inside the mark, so A reads MARKED by B's mark. The new rule also counts
  a token inside the nearest mark itself (the mark text, plus the text between the mark and the token). So A reads CHECK there,
  and so does B in `local A and B`. The nearest mark is still chosen by the distance between the mark and the token, as today.
- **NOTE 4: the cites column is ASCII digits.** `read_known` takes a cites cell only when it is all ASCII digits (`[0-9]+`).
  Today `isdigit()` admits `²`, and then `int()` raises ValueError. With the change, a `²` cell reads as no count, so its key
  reads UNKNOWN.
- **LOW 2: new selftest arms.**
  - A17, two marks in one window. A token's nearest mark decides, and its farthest mark would make it CHECK.
  - A18 (`see A and local B`) and A19 (`local A and B`), the two LOW 1 shapes. They live in separate files, so each side of
    the rule has its own arm.
  - K5, a KNOWN count above the finding (3 against 2). K6, a cites cell of `²`.
  - R1 and R2, which call `run()` itself on the fixture repository. R1's KNOWN labels every key that has only PRIVATE rows and
    leaves the CHECK keys out, so it expects rc 1. R2's KNOWN labels every key, so it expects rc 0. The counts in both are
    derived from the fixture census's own rows.
  - The K arms catch an exception and report it as the arm's result, so a parse error fails one arm, not the whole selftest.
- **NOTE 3:** a dated insertion at `RESULTS-SHAS-956.md` PC2. It says the cited row is line 65 at c76a451f; it was line 64
  when the page was written.
- **The record:** `mutants_957.py` runs row 956's twelve mutants plus six new ones. This page, `RESULTS-SHAS-957.md`, and a
  STATUS row 957 note in the census's docstring.

## Predictions
- **PQ1, the real tree.** At this branch's head with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows. Outside
  `errata/shas/`, every TSV row (class, file, line, token) equals the c76a451f run's rows under row 956's tool, so no row moves.
  This rests on a store-free scan before this pin, which imported row 956's tool unchanged and compared its mark test with the
  new one over every `.md` unit at c76a451f. It found 16 `local` marks and 0 tokens whose class would differ. A positive
  control on the read's two fixtures read MARKED under row 956's rule and CHECK under the new one, so the scan can see a move.
  `KNOWN-SHAS.tsv` keeps its 33 keys and 68 cites, unless this row's own pages add a PRIVATE or CHECK cite. They are written to
  add none.
- **PQ2, red first.** With the arms added and the rule and parse still as in row 956, the selftest fails exactly 3 arms:
  - A18 and A19, each with its CHECK row reading MARKED.
  - K6, which raises ValueError.
  A17, K5, R1 and R2 pass on row 956's tool, because they guard against mutants, not against today's code.
- **PQ3, green.** With the rule and parse changed, 28 arms, 0 failed: row 956's 21 plus A17, A18, A19, K5, K6, R1 and R2.
- **PQ4, mutants.** `mutants_957.py` runs 18 mutants, and all 18 are killed, each failing exactly its pinned arms.
  - The six new mutants:

    | mutant | change | fails |
    |---|---|---|
    | M13 | the after-mark region stops at the mark's start | A18 |
    | M14 | the before-mark region starts at the mark's end | A19 |
    | M15 | the count test `!=` becomes `<` (the read's E1) | K5 |
    | M16 | the nearest mark becomes the farthest (the read's E2) | A17 |
    | M17 | `run()` returns 0 | R1 |
    | M18 | the cites test goes back to `isdigit()` | K6 |
  - Four old pins widen, because the new arms carry what those mutants remove:
    - M1 (no mark) adds A17, A18, A19 and R1. With no mark there is no CHECK row, so R1 reads rc 0.
    - M8 (no `local` mark) adds A18 and A19.
    - M11 (no CHECK) adds A18, A19 and R1.
    - M12 (count ignored) adds K5.
  - The other eight old mutants keep their pins.
- **PQ5, stability.** The selftest, run 10 times, reads 28 arms with 0 failed each time. `mutants_957.py`, run 3 times, reads
  18 of 18 as pinned each time.
