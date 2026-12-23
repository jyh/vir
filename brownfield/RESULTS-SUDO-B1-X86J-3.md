# RESULTS — STATUS-vir row 774: B1's CLOSED x86 witness and MAIN side (pinned aba5dbc; ADDENDUM 1 c2a560c)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the concrete sizes measured (bf-691) and the pin with
its generator (aba5dbc, blind to the object); the object (214e370) and its one build bf-692, with the regenerated headline list;
the two reds, committed before their builds (65d5c3d); bf-693 (ABORTED) and bf-694; ADDENDUM 1 with the replacement red's tool
(c2a560c), the replacement (54bc612) and bf-695 (579e6dd).

**B1's two x86 theorems are not vacuous, and at row 744's input B1's compiled code reaches `done` with no resource exit.**
S2B/X86WitBj applies `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` (B1 and p2) at every closed argument (two library
`example`s), with no `NoBug` premise anywhere; `unesc_b1_x86j_value_mainBj` drops the resource disjunct of B1's closed application.
It is a DELTA on row 745's X86WitUnj (imported): p2's conjunct, the machine and the source facts are reused.

| id | measured | verdict |
|---|---|---|
| B1W1 | X86WitBj `cmp` 0 against the pinned dry file (105 lines, 6,150 B). | **HOLDS** |
| B1W2 | bf-692, the FIRST build (target X86WitBj; the module 20 s): `saltbuild EXIT=0`, 0 errors in both orders (0 and 0), 0 `sorry`; `bytesBj_eq` on [propext]; `unesc_b1_x86j_value_closedBj`, `okBj`, `unesc_b1_x86j_value_mainBj` on [propext, Classical.choice, Quot.sound]. Warnings naming the file: two, "Definition … is a proposition" (closedBj, mainBj, `def`s as in the template). | **HOLDS** |
| B1W3 | The `#check` of `unesc_b1_x86j_value_mainBj` in its own message block: 1 × each of `∃ mm`, `S3.R3`, `done ws`, `VRel`; **0 `∨`, 0 `ResWhy`**. | **HOLDS** |
| B1W4 | `tools/mk_headlines_x86j.py 214e370 --write`: 23 rows, the same names. `harness/headline_apps.py --sha 214e370`: **GROUNDED 23, UNGROUNDED 0**, OPEN 0, GROUNDED-UNLOGGED 0; diffed row by row against a1d68c1's reading, exactly `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` changed, UNGROUNDED → GROUNDED. | **HOLDS** |
| B1W5 | bf-693 (R1, `bytesBj_eq` at p1's 453625): **`Stack overflow detected. Aborting.`, `saltbuild EXIT=134`, 0 error lines** (both orders 0, plain 0), not ONE error at :25:2. | **FALSIFIED** |
| B1W5b | (ADDENDUM 1, pinned before the replacement existed) bf-695 (`bytesBj_lt`'s bound at 453626): `saltbuild EXIT=1`, **ONE error, at :28:19** (`decide` proved the proposition false); both orders 1 and 0, plain 1; no overflow. | **HOLDS** |
| B1W6 | bf-694 (R2, okBj at fuel 154): `saltbuild EXIT=1`, **ONE error, at :95:80**; both orders 1 and 0, plain 1. | **HOLDS** |
| B1W7 | **5 logs (bf-691..695) against the bound 4**: the fifth is the replacement red B1W5's failure made necessary. `git diff --name-only --diff-filter=MDR aba5dbc^..579e6dd` from the toplevel lists exactly brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv; with `A`, 13 new files (the control). The generator: 0 commits after its pin. | **PART FALSE** (the budget) |

**5 of 7 HOLD; B1W5 FALSIFIED; B1W7 PART FALSE. The addendum's B1W5b HOLDS.**

## What failed, and the rule
B1W5's red changed the HEAVY half of the count/bound split: `bytesBj_eq`'s exact count, a `decide +kernel` over B1's 488,554 code
bytes. FALSE, it does not fail cleanly: the build aborts with a stack overflow and no error line, which reads as a crash, not a red.
A seat card records exactly this (k7's kswit-001, 2026-12-03) and says why the template splits the count from
the bound; I had it and pinned R1 on the heavy half regardless. The rule, added to that card: **a red on a count/bound pair changes
the SMALL decision (the bound or a use), never the heavy exact count; the walk's false `decide +kernel` (R2, 154 steps) failed
cleanly, the byte count's did not.**

## What the measurement shows
- B1 is LONGER than p1 at x86: 488,554 code bytes against 453,625 (+34,929, p2's block 5 added), and at this input 4 more run₂
  steps (137 against 133) and 4 more word steps (154 against 150; least walk fuel 155 against 151). B1W5b's red states the
  first fact as a checked proposition: B1's code does not fit in p1's byte count.
- The input "a" is off p1's bug, so the witness grounds B1's theorems without separating B1 from p1 there; B1's distinction is its
  missing `NoBug` premise, which no application in this file supplies.

## Where the agent-written fixes stand
Both hardened agent-written fixes, A1 (c-ares) and B1 (sudo), are now proved through x86 by G with their version theorems against the
shipped fixes, and every one of the 23 hardened x86 headline theorems is GROUNDED by a closed application (rows 771, 774).
