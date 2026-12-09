# RESULTS — a fourth mark shape, five arm gaps and a parse (row 957)

The predictions are `PREDICTIONS-SHAS-957.md`, pinned in this branch's first commit (df8ff060), before the tool changed. The
rule, the parse, the new arms and `mutants_957.py` are one commit (737748ee). The census's header says what each class means.
The row comes from a non-author read of #153 at c76a451f: 0 HIGH, 0 MED, 2 LOW, 4 NOTES. LOW 1, LOW 2, NOTE 3 and NOTE 4 are
taken here. NOTES 1 and 2 are limits that `RESULTS-SHAS-956.md` already states, and they stand.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), without `--forge`.

| rev | tool | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c76a451f | row 956 | `KNOWN-SHAS.tsv` | 1,782 | 1,184 | 212 | 70 | 28 | 39 | 40 | 209 | 0 + 0 | 0 |
| 737748ee | row 957 | `KNOWN-SHAS.tsv` | 1,786 | 1,188 | 212 | 70 | 28 | 39 | 40 | 209 | 0 + 0 | 0 |
| 737748ee | row 957 | header only | 1,786 | 1,188 | 212 | 70 | 28 | 39 | 40 | 209 | 40 + 28 | 1 |

The 4 new tokens are PUBLIC cites of c76a451f in the predictions page.

## The predictions, scored
- **PQ1 HOLDS.** At 737748ee with `KNOWN-SHAS.tsv`, the census reads rc 0 with 0 unknown rows. Outside `errata/shas/`, the
  1,749 TSV rows (class, file, line, token) equal c76a451f's run under row 956's tool, row for row. A control on that
  comparison changed one outside row's class in a copy of the head's TSV, and the comparison reported it, 1 row on each side.
  `KNOWN-SHAS.tsv` is unchanged: 33 keys, 68 cites. The pre-pin scan that this rests on found 16 `local` marks in the tree,
  and 0 tokens whose class differs between the two rules.
- **PQ2 HOLDS.** With the arms added and the rule and parse still as in row 956, the selftest read 28 arms and 3 failed:
  - A18 and A19, each reading its CHECK row as MARKED.
  - K6, which raised ValueError (`int('²')`).
  A17, K5, R1 and R2 passed.
- **PQ3 HOLDS.** After the change: 28 arms, 0 failed.
- **PQ4 HOLDS.** On the first run, `mutants_957.py` read 18 run, 18 killed, 18 as pinned. The four widened pins (M1, M8, M11,
  M12) failed exactly as the pin listed. `mutants_955.py` reads 10 of 10 and `mutants_956.py` reads 12 of 12, as pinned, with
  their pins widened in place; each file's docstring says so.
- **PQ5 HOLDS.** See "Stability".

## What each new arm guards
| arm | its text, or what it calls | the mutant it kills |
|---|---|---|
| A17 | two marks in one window, `not public: Y, X *(no public copy)*` | M16, the farthest mark (the read's E2) |
| A18 | `see A and local B` | M13, the region after the token stops at the mark |
| A19 | `local A and B` | M14, the region before the token starts at the mark's end |
| K5 | a KNOWN count of 3 against 2 cites | M15, `!=` becomes `<` (the read's E1) |
| K6 | a cites cell of `²` | M18, `isdigit()` again |
| R1 | `run()` with every PRIVATE key labelled and no CHECK key labelled: rc 1 | M17, `run()` returns 0 |
| R2 | `run()` with every key labelled, its counts derived from the fixture's rows: rc 0 | none of the 18 (a guard against a run that always fails) |

## Stability
The selftest ran 10 times: 28 arms, 0 failed, 0 skipped, each time. `mutants_957.py` ran 3 times: 18 of 18 killed as pinned,
each time.

## Limits
- The real tree has 0 rows of the LOW 1 shape, so this row changes no number on any page. Its arms are fixtures.
- R1 and R2 derive their KNOWN counts from the census's own rows, so they test `run()`'s exit code, not the counts. K1, K2,
  K4, K5 and K6 test the counts.
- NOTE 1's limit stands, and the census still does not flag it: a mark that closes one cite and sits just before the next,
  with no token between them, is read as the next cite's mark (`RESULTS-SHAS-956.md`, "Limits").
