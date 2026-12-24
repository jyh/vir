# RESULTS-CARES-BEHIND: where the bytes of a name do not fit, the checked c-ares 1.11.0 writer ends in FAULT, its buffer full and the name untouched, wherever the name lies, right behind the buffer too (row 1094); and right behind the buffer in raw cells, whether they fit or not (row 1102)

Scored 2026-12-22 by the 335th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-BEHIND (ad30d853). Six Lean runs: bf-1476 to bf-1478, red; bf-1479, both files green; bf-1480, the probe, green; bf-1481, the reds.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**In one sentence** (`wvc_fault_any`): where the bytes that `enc` writes for a name do not fit the buffer, the writer compiled with bounds checks ends in FAULT, the name and every other cell of the caller hold what they held, and each cell of the buffer holds the byte that belongs there, wherever name and buffer lie, as long as they do not overlap (and within the premises that are named at the end of this page).

`wvc_fault_full` (row 1095) had this with one premise more, `hap`: the name does not lie in the first |out| cells from the buffer's start. That left out the one place where the writer's overflow does harm to the name: right behind the buffer, where the unchecked writer puts a 0 on its first byte for 191 of 5,471 names (`RESULTS-CARES-NAME.md`). (*Row 1105:* that is the cut-out writer with a buffer of its own; the byte that the library's function writes behind its allocation is another one, `RESULTS-CARES-HARM.md`.) The other premises are the same, word for word, and so is the end.

An example with no premise left (`behind`, `attempts/CaresBehindProbe.lean`), in the source language: a buffer of two cells at 1000, and `\.` with its NUL in the three cells from 1002. `hap` is false there (`not_hap`). A run faults, the buffer holds 1 and 46, and the name is 92, 46, 0 as before.

## How: a run does not look at where its regions lie
`hap` was a premise of the proof. The proof runs the writer in a buffer that is long enough and lets the short one follow; that long buffer would lie on the name.
So the name is moved. `Brownfield/Rename.lean` names no program: take a run, and a second store that has each region at another place, with the same length and the same cells (`Twin`). Then the run with its pointers renamed goes step by step with the first one, and it is refused where the first is refused. No primitive reads a pointer and none gives one, a cell holds a number, and `load` and `store` ask for a region and an index. Asked are: the renaming is injective, no regions overlap, and the code has no `alloc`, no `free` and no pointer in its text.
A store is finite, so there is a place above everything. The name goes there, `wv_fault_full` speaks, and the exchange of the two places brings the run back.

## The theorems
| name | file | what it says |
|---|---|---|
| `eval_ren`, `step_ren`, `run_ren` | `Brownfield/Rename.lean` | evaluation, a step and a run go with a renaming of the pointers |
| `fault_renamed` | the same | the source language: a run that faults, faults at the twin store too, and leaves twins; no program is named |
| `wv_fix` | `Brownfield/S2B/CaresBehind.lean` | no pointer stands in the writer's text (the kernel) |
| `wv_fault_any` | the same | `wv_fault_full` without `hap`; the store is sound, and the caller's other cells do not lie on the two regions |
| `wvc_fault_any` | the same | the first sentence, at the machine, in the layout's terms |
| `old_from_new`, `not_hap`, `behind` | `attempts/CaresBehindProbe.lean` | the old statement from the new one; the example |

## Scores
| id | verdict | measured |
|---|---|---|
| BH1 | **HOLDS** | Rename.lean green at its third build, the last that the pin allowed (bf-1478); the first two had errors of form, seven in all |
| BH2 | **HOLDS** | on propext alone |
| BH3 | **HOLDS** | compared by a script, word for word; `hap` is out, `hd` and `hw` are in |
| BH4 | **HOLDS** | the same script: `hap` is out and nothing is in. Its text was put in by a script; one step of it had `hap` for "the two pointers differ", which the store says |
| BH5 | **HOLDS** | bf-1480 `saltbuild EXIT=0` |
| BH6 | **HOLDS, with four errors where the file said three** | bf-1481 `saltbuild EXIT=1`, at 226, 237 and 251 as written there: each cell said to hold the next byte; a renaming that is not injective, two errors at the one line; a primitive that reads a pointer as a number |
| BH7 | **HOLDS** | two new files and two in `attempts/`; no heartbeat limit raised (`wv_fix` has `maxRecDepth 200000`) |

## What it is not
- **`wvc_fault_any` speaks in the layout's terms** (a store, `DriverCall`), at any addresses. In raw cells there are two places: `wvc_ran_full` has the name in front of the buffer, where `s4/run_cares.c` puts it, and `wvc_ran_behind` has it right behind (*row 1102*, below). Another place in raw cells, one with a gap for instance, is not proved.
- *Row 1101*, a test by another head (its script is not in this folder): the same machine code with the name at six places in the buffer's page, right in front of the buffer and 0, 1, 2, 5 and 900 cells behind its end. At each place 20,244 calls end in FAULT with the buffer full and 9,576 return with the text, and no other cell changes. `hap` is false on all 20,244 at 0 cells, and on 16,141, 12,293 and 2,246 at 1, 2 and 5. The unchecked program changes the name at these four places, on 19,572, 16,007, 12,229 and 2,246 calls (a write of the value that was there does not show).
- It is the FAULT's end. Where the bytes fit, the older theorem (`wvc_done`) had no such premise.
- `fault_renamed` speaks of a run that faults, in the source language. Of one that returns it says nothing.
- "Wherever" is within the premises that `wvc_fault_full` had: the regions lie where the layout can hold them (`hpl`), the cells hold 64-bit numbers (`hcl`), and a label of the name is shorter than 2^31 bytes. The machine is x86lean's model, and a cell of 64 bits holds one byte. It is one function of c-ares, cut out as `object-CARES/` says.

## The price
5 to 7 Lean runs were pinned. It took 6.

## Row 1102: the same place in raw cells
Scored 2026-12-22 by the 336th vir head against addendum 1 of the predictions (d9318142). Three Lean runs: bf-1482, green at the first build; bf-1483 and bf-1484, the reds.

**In one sentence** (`wvc_ran_behind`, `Brownfield/S2B/RanBehind.lean`): called as `s4/cares_name_behind.py` calls it, with a buffer of Lu cells and the name in the cells right behind them, the writer compiled with bounds checks comes back to its caller; the bytes of `enc` fit, they stand in the buffer, and the answer is their number, or 4294967295 where `enc` refuses the name; or they do not, the status is FAULT, and the buffer is full with the first of them; and in both cases the name with everything behind its NUL, the 512 cells in front of the buffer and the M cells behind the name are as they were.
It speaks of registers and 64-bit words and names no store and no layout. Its premises are those of `wvc_ran_full` but for the two lines that say where the name is. All 29,820 calls of NM9 are calls of this kind: the ones that end in FAULT and the ones that return.

The shortest name with the CVE's bug, with no premise left (`wvc_closed_behind`): `\.` right behind the two cells that 1.11.0 allots for it. The status is FAULT, the two cells hold 1 and 46, and the name is 92, 46, 0 as before. The unchecked writer puts a 0 on its first byte there; that was a test (NM10), and for this call it is a theorem since *row 1104*: `wvu_closed_behind` (`RESULTS-CARES-HARM.md`).
*Row 1103:* two closed calls of the other end (`attempts/Read1103Probe.lean`): `\.` behind three cells comes back with 3 and 1, 46, 0; `a..`, which `enc` refuses, comes back behind two cells with 4294967295 and 1, 97; the name is as before (of `a..` the call shows the first byte; `wvc_ran_behind` has them all). Of the 9,576 calls of NM9 where the bytes fit, 2,548 are of refused names.

**How:** the call's premise asks that the machine's memory represents a store. `rep_of_held` (row 1077) gives that for every store whose cells the machine holds. So four regions side by side are written down, and `wvc_done` and `wvc_fault_any` speak of them. None of the older files is touched.

| id | verdict | measured |
|---|---|---|
| BH8 | **HOLDS** | bf-1482 `saltbuild EXIT=0`, the first build |
| BH9 | **HOLDS** | both statements and both structures compared by a script, by tokens |
| BH10 | **HOLDS** | in the same build |
| BH11 | **HOLDS, one of the three at the second try** | bf-1483 `saltbuild EXIT=1`: red at 140 and 176 as written there. The first mutant was red by a timeout (at 106 and at the head of its theorem, not at 118), which shows nothing of its statement. bf-1484, the same statement with a last step that decides: two errors, at 217 and 229 as written there, and the true statement with that step green |
| BH12 | **HOLDS** | one new file and two in `attempts/`; no heartbeat limit raised |
| BH13 (*row 1103*) | **HOLDS** | bf-1487 `saltbuild EXIT=0`, the reader's two closed calls; the second shows the name's first byte only |

2 to 5 Lean runs were pinned. It took 3. *Row 1103:* read by another head the same day (5db845ac..db449a3d). The statement is `wvc_ran_full`'s but for the name's place, and `CalledB` has the numbers of the changed runner, both compared by scripts of that head; no score changes. Mended: the title did not say "where the bytes do not fit", and the sentence above had "their number" for the refused names too.

*Row 1094 and its page were read by another head the same day (row 1101, ef581971..5db845ac): the theorems say what this page says of them, no score changes; the statements compared once more by a script of that head. The sentences marked row 1101 are from that read.*
