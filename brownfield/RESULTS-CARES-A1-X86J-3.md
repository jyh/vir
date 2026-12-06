# RESULTS — STATUS-vir row 771 stage 2b: A1's CLOSED x86 witnesses and MAIN sides (pinned d6bf84e)

Scored by the 183rd vir head on local branch `brownfield-layer`. The order: the concrete sizes measured (bf-685, bf-686) and the
pin with its generator (d6bf84e, blind to the objects); the objects (2eabc05) and their one build bf-687 (53ce513, with the
regenerated headline list); the three reds, committed before their builds (ba07197); bf-688..690 (6895214).

**A1's two x86 theorems are not vacuous, and at the name "a" their compiled code reaches `done` with no resource exit.**
`cares_count_a1_x86j_closedK` (S2B/X86WitKA1j) applies `cares_count_a1_x86j_value` at "a" with every premise closed, on X86WitZv's
store, layout, CPU and driver call unchanged (A1's needs and stub head fit them: bf-686); `cares_count_a1_x86j_mainK`
(S2B/X86MainKA1j) drops its resource disjunct: A1's compiled count returns a word VRel-related to cntA1 = 3.
`cares_versions_a1_x86j_closedV` (S2B/X86WitEA1j) applies `cares_versions_a1_x86j` at "a" (every argument parsed from the
theorem's own binders, `hoff` gone) and `cares_versions_a1_x86j_mainV` (S2B/X86MainEA1j) takes all four conjuncts to `done`: A1's
count, the 1.11.0 writer in A1's room, the 1.12.0 size function and the 1.12.0 writer, no hypothesis, no resource disjunct. The two
versions files are DELTAS on row 739's (imported): A1 changes only the count, so the store, layouts, the writers' and the size's
code facts and walks are reused; the one new walk is the writer's in A1's room.

| id | measured | verdict |
|---|---|---|
| Q1 | The four objects `cmp` 0 against the pinned dry files (X86WitKA1j 99 lines, X86MainKA1j 37, X86WitEA1j 47, X86MainEA1j 42). | **HOLDS** |
| Q2 | bf-687, the FIRST build (targets X86MainKA1j, X86MainEA1j; 9 s): `saltbuild EXIT=0`, 0 errors in both orders (0 and 0), 0 `sorry`. The nine axiom lines: `hKA1Zk` and `roomKA1` on [propext]; `…_runK`, `…_closedK`, `okKA1j`, `…_mainK`, `…_closedV`, `okWA1j`, `…_mainV` on [propext, Classical.choice, Quot.sound]. Warnings naming the four files: five, each "Definition … is a proposition" (the five `def`s: runK, closedK, closedV, mainK, mainV, as in the template files). | **HOLDS** |
| Q3 | Each `#check` counted in its own message block (a script over the log): `…_closedK` and `…_closedV` begin at `∃` (0 `→`); `…_mainK` 1 × each of `∃ mm`, `S3.R3`, `done ws`, `VRel`, **0 `∨`, 0 `ResWhy`**; `…_mainV` **4 × each, 0 `∨`, 0 `ResWhy`**. (The closed witnesses carry their resource disjuncts: closedK 1 `∨`, closedV 4, as their statements do.) | **HOLDS** |
| Q4 | `#eval`s: X86MainKA1j `some 100` (:28) and `some 123` (:32), the reproductions of bf-686; X86MainEA1j **`some 647`** (:36), the predicted writer stop. | **HOLDS** |
| Q5 | `tools/mk_headlines_x86j.py 2eabc05 --write`: 23 rows, the same 23 names as at ca36cee. `harness/headline_apps.py --sha 2eabc05` over it (selftest 25 arms, 0 failed): **GROUNDED 21, UNGROUNDED 2** (`unesc_b1_x86j_value`, `unesc_versions_b1_x86j`), OPEN 0, GROUNDED-UNLOGGED 0. Diffed row by row against ca36cee's reading: exactly A1's two rows changed, UNGROUNDED → GROUNDED. | **HOLDS** |
| Q6 | bf-688 (R1, hKA1Zk's bound 3): `saltbuild EXIT=1`, **3 errors**, at :18:43 (`decide` proved the proposition false), :58:92 and :90:71 (Application type mismatch at the argument), counted in both orders (3 and 0; plain `grep -c error` 3). | **HOLDS** |
| Q7 | bf-689 (R2, okKA1j at fuel 100): `saltbuild EXIT=1`, **ONE error, at :19:81** (`decide` proved the proposition false); both orders 1 and 0, plain 1. | **HOLDS** |
| Q8 | bf-690 (R3, okWA1j at fuel 647): `saltbuild EXIT=1`, **ONE error, at :24:77**; both orders 1 and 0, plain 1. | **HOLDS** |
| Q9 | 6 logs (bf-685..690) against the bound 6, all P2. `git diff --name-only --diff-filter=MDR d6bf84e^..6895214` from the toplevel lists exactly brownfield/HEADLINES-BROWNFIELD-X86-HARDENED.tsv; with `A` added, 17 (the 16 new files: the control). Measured at 6895214, BEFORE the record commit, which adds this file and edits packets/PACKETS.md (the packet index every stage's record updates). The pin and its generator: 0 commits after d6bf84e. | **HOLDS** |

**9 of 9 HOLD.**

## What the measurement shows
- A1's compiled count is 8,190 bytes shorter than 1.11.0's hardened count (51,040 against 59,230) and, at "a", stops 23 word
  steps sooner (100 against 123); run₂ returns at step 90 against 111. That is consistent with block 8 (the last byte's '.'
  load and test, which A1 dropped; row 765's print differs from 1.11.0's hardened term in one line) being the whole difference
  at "a", but this stage did not count block 8's word steps on their own: an inference, not a measurement.
- At "a" the two counts agree (cntA1 = cntK = 3), so the writer's run in A1's room is 1.11.0's (stop 647, R3's boundary). The
  witness grounds the version theorem; it does not separate A1 from 1.11.0. They differ only on names whose last byte is '.', where
  1.11.0's count is one short (row 762); a witness there is the bug's input and is not this stage.
- R2 and R3 tie the kernel's walks to measured and derived boundaries: least fuel = stop + 1 for both runs.

## What it says, and what it does not
- Row 771 is DONE: the hardened agent-written c-ares fix A1 is proved through x86 (stages 1, 2a) and grounded at a concrete name
  with no resource exit (this stage), for its count and its version theorem.
- NOT the same for B1: `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` (row 770) have no closed witness; the instrument reads
  both UNGROUNDED. Its template exists (X86WitUnj, row 745's hardened p1 witness). A new queue row, not this stage.

## Slips (disclosed)
- bf-685: my probe's one `#eval` used `base0` outside its namespace (EXIT=1); its five other lines printed; bf-686 re-ran it
  qualified. Both logs count in the budget.
- My first dry-run census listed 25 findings, all against the mutants written into the same scratch directory (the census
  indexes `--dry DIR`); re-run over the four objects alone: 0. Not a finding about the objects.
- One empty heredoc to an interpreter, refused by the harness hook before anything ran.

**LATER (2026-12-06, the 193rd head; desk ADZ):** the UNGROUNDED readings above are superseded. At df01d820 the harness reads A1's two and B1's two (`unesc_b1_x86j_value`, `unesc_versions_b1_x86j`) GROUNDED, and all 31 hardened x86 headlines GROUNDED (logs/headline-apps-810-df01d820.out, RESULTS-OUT-GROUND).
