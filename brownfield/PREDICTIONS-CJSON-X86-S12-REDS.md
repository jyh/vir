# PREDICTIONS-CJSON-X86-S12-REDS: `cj_value_typed` with two false posts and once as it is (row 1053)

2026-12-24, the 371st vir head, local branch `row1053`. **Written and committed before build 6 of at most 28 (bf-1564).** The file is `attempts/CjsonS12Reds.lean`, built alone; it has not been elaborated.

Three copies of S2B/TransferCj's `cj_value_typed`, each in its own namespace, with the theorem's own proof text:
- **A** (`value_A`): the post says that the buffer is left as it was, `s ++ [0]` in place of `region s out`.
- **B** (`value_B`): the post says that the run returns 1.
- **C** (`value_C`): the statement as it is. The control.

| id | prediction |
|---|---|
| R1 | bf-1564: `saltbuild EXIT=1` |
| R2 | exactly 2 error lines, both in this file: one at line 30 (A's `exact`) and one at line 53 (B's `exact`); each is a mismatch of types. None at line 76 or in C |
| R3 | `value_C` prints `[propext, Classical.choice, Quot.sound]`. `value_A` and `value_B` each print a line with `sorryAx`. **The second sentence is the one I am least sure of:** a declaration that failed has printed no axioms before (bf-680) |
| R4 | 0 `Built` lines: the file's imports were built by bf-1563 |

## What the reds would and would not show
- A and B change the POST. They show that the proof text does not close for a buffer that was not minified, or for another return value. They do not change the term: nothing here shows that a different program fails `cj_value_typed`.
- A is false as a statement only when `region s out` is not `s ++ [0]`; for a text that the SPEC leaves as it is, A's post is true. The red is of the proof for every s, not of each instance.

## Wrong if
The file's three statements differ from the theorem's in more than the one place named for each (a diff of each against TransferCj's lines says); the predictions' commit is not an ancestor of the commit that holds bf-1564's log.
