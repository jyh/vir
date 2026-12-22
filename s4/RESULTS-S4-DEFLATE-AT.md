# RESULTS — the DEFLATE theorem at the addresses S4 uses, and the start state of the test

The predictions are `PREDICTIONS-S4-DEFLATE-AT.md`, pinned at 4149e6b9 before any line of `DeflateAt.lean` or of the start-image check
was written. This page scores them. Nothing proved is edited, and no file of `k7/` or `deflate/` changes.

**In one line:** for every input and output limit below 2^32 bytes, the x86 model, started in the test's start state at the test's
addresses, is proved to come back to the loop head with the answer of the DEFLATE specification in its memory, or to leave the loop with the
out-of-room status RES, which the proof does not rule out for any input (*later the same day a second theorem does:
`RESULTS-S4-DEFLATE-ROOM.md`*); and the start state that the C file builds is the theorem's, in
all 626 runs of the test.

## What is proved
It is for every byte string below 2^32 bytes, every OUTMAX below 2^32, both readings, any instruction lengths from 1 to 15 bytes, any ENV
room up to 65,520 bytes, any STACK room from 16 to 65,528, and any machine in `AtHead` on the layout. The file is `s4/DeflateAt.lean`.

| theorem | what it says |
|---|---|
| `layD_ok` | the layout premise `Lay3.Ok` holds at `run.c`'s addresses |
| `start_exists` | a machine in the start state exists, for every input |
| `start_cells`, `initCell_rest` | what the start region holds, cell by cell; it is 0 between the input and the last 137 cells |
| `length_k` | the code is 14,173 instructions, whatever the lengths are |
| `deflate_at` | the machine gets to H with the specification's answer, or to X with RES |
| `oneA_at`, `badType_at` | closed instances: 4b 04 00 gives the one byte 61, and 07 is rejected; or RES |

"The answer" is what `run.c` reads. If `VIRDeflate.run` accepts with output o: cell 0 is 98, cell 3 is the length of o, that length is at
most OUTMAX, and cell 2080 + n + i is byte i of o. If it rejects: cell 0 is 99.

This composes two theorems that no theorem composed before: `K7.deflate_x86_NS`, from the source program to the x86 model, and
`VIRDeflate.Step.correct`, from the source program to the meaning of DEFLATE.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| DA1 | green, on the three standard axioms | **HOLDS** | run s4d-005, `saltbuild EXIT=0`; the axioms of 11 theorems printed, none outside propext, Classical.choice, Quot.sound |
| DA2 | the kernel evaluates the count with the lengths free | **HOLDS** | 14,173 |
| DA3 | no premise added, no bound moved | **HOLDS** | the statements are the pinned ones |
| DA4 | twelve numbers of the C file equal the Lean layout's | **HOLDS** | 12 of 12 (`layout_at.py`) |
| DA5 | the start image equals the theorem's start state, 626 of 626 | **HOLDS** | 5 registers, 4 words and every cell of every region: 42,019,039,664 cells, 6,698,537 of them not 0 |

**Run it again:** `K7=… SALTBUILD=… s4/s4-deflate-at.sh NAME WORK`, about a minute. It first writes the 250 mutated streams, which
are not committed (`deflate/corpus/gen_corpus.py --check deflate/corpus/data`). The Lean controls are `reds_at.py WORK DM`. *(2026-12-19, later: their
output over this tree's compiler is kept, `logs/reds-at-dm-001.log`, every copy as recorded below; the runs that this page was written from left no log. The script
now also refuses a wrong exit line, a `sorry` and an error from a limit of Lean, as `RESULTS-S4-ROUTER-TIME.md` says.)* *(Later again, after a non-author read
of #174, which found that the script saw no `sorry` in the quotes Lean prints, read only an error's first line for a limit, missed the kernel's timeout and memory
and simp's steps, and read no error outside the copies' own file: `logs/reds-at-dm-002.log`, by the script that does, the same as `reds-at-dm-001.log` past
its header.)* *(And after a round-2 read of #174, which found that a line of an error beginning with a quote or with the word `info` or `warning` ended the
error's text: `logs/reds-at-dm-003.log`, by the script that ends it only at a real message, the same as `reds-at-dm-002.log` past its header.)*

## The start image
`run.c` is compiled unchanged but for one macro, and the driver loop's image is replaced by a probe of 49 bytes that stores the registers
it finds at H and leaves at X. So the check reads what the program would have met: the registers after the C file's assembler line, and the
memory after its loader. *(2026-12-19, later: the probe is now compiled at `-O1`, as the test is; it was `-O2`. Run s4d-008: 626 of 626 again.)* Lean prints `initCell` for each run, and the two are compared cell by cell.

## The controls
**In the Lean file.** Each fails first where it was predicted to. Three of the five also fail in places that the prediction did not name.

| id | the change | predicted | fails in |
|---|---|---|---|
| DM1 | H inside the code | the lemma that keeps the two pieces of code apart | `apart_code`, and nothing else |
| DM2 | the region on STACK | `layD_ok` at `stk_live`; the closed instances may follow | there, and `oneA_at`; also `atHead`, not named: the control block then lies inside the region |
| DM3 | no upper bound on the lengths | the lemma that bounds the code's bytes; the closed instances need not fail | `bytes_k` and `bytes_loop`, which are two lemmas; both closed instances do fail, because they still supply the bound |
| DM4 | 98 and 99 exchanged | the lemma that reads the final store, not `deflate_at` | `answer_of`, and not `deflate_at`; also both closed instances, not named, because their statements give the numbers |
| DM5 | no RES alternative | `deflate_at`; the closed instances may follow | there, and both closed instances |
| DM6 | BUF moved in a copy of `run.c` | `layout_at.py`, naming `buf` only | so: 11 of 12 equal, `buf` differs |

**In the C file.** All eight name exactly the predicted field.

The seven wrong start states DL1 to DL7 are the ones that gave zlib's answer on 313 of 313 streams. The test cannot see them; this check names
each one.

| id | the change to `run.c` | predicted | named |
|---|---|---|---|
| DL1 | the ENV bound is 0 | [CB + 16] | that, and nothing else |
| DL2 | the STACK bound is 0 | [CB + 24] | that, and nothing else |
| DL3 | the STACK bound is rsp0 | [CB + 24] | that, and nothing else |
| DL4 | the region's length is 2^40 too large | [env0 + 8] | that, and nothing else |
| DL5 | rsp is 8 too low | rsp | that, and nothing else |
| DL6 | the last entry of the distance table is 24,578 | that cell | cell 67,112,445, and nothing else |
| DL7 | the last entry of the length table is 259 | that cell | cell 67,112,386, and nothing else |
| DL8 | a zero cell between the output and the tables is 1 | that cell | cell 67,112,341, and nothing else |

## What went wrong on the way
- The first run of the file (s4d-002) had seven errors, all of elaboration: an argument that `omega` could not see through, a witness not
  given, and an address that two definitions spell differently. None was a fault in a statement. Run s4d-001 elaborated `Emit.lean` by
  mistake, and its log is not kept.
- The check script first failed on fewer jobs than workers. It never ran in that state on the 626.

## Limits
- **RES is not excluded.** The theorem allows the out-of-room exit for every input, and no proof bounds the room. The test saw no
  RES in 626 runs with 64 KiB each. *(2026-12-19, later: `S4D.deflate_room`, in the same file, has no RES alternative, from 328 bytes of ENV
  and 192 of STACK: `RESULTS-S4-DEFLATE-ROOM.md`.)*
- **The theorem reaches the answer and says nothing after it.** It gives no number of steps, and it does not say that the answer stays. The
  test reads the cells about 2 ms after the mode cell changes, not at the loop head. *(2026-12-19, later: `deflate_room` says that the answer is
  there again at arbitrarily late visits to the loop head, and `deflate_time_phases` that the first one comes within a number of steps that is
  linear in the sizes: `RESULTS-S4-DEFLATE-TIME.md`.)*
- **Between the theorem and the test there is still** that the processor does what the x86 model does, and that the bytes are the program's
  (decoded, 14,173 of 14,173, in `RESULTS-S4-DEFLATE.md`).
- **The start image was read under Rosetta 2 only**, not on the x86-64 processors. It is the same C file there.
- **`AtHead` is all that is compared.** Other registers and flags are not in the theorem's start state, so nothing here speaks of them.
- **"The meaning of DEFLATE" is this repository's Lean specification**, `VIRDeflate.run`. That it agrees with zlib is a test (X5, 313 streams).
- **It is about the compiler at 859bce8b**, which `k7/` pins; at 2e1bf2ec master's emits the same bytes (`RESULTS-S4-MASTER.md`).
  *(2026-12-19, later: the same theorems are proved over this tree's compiler too: `RESULTS-S4-MASTER-THEOREMS.md`.)*
- Read by a non-author at 4fc45a7b (#168); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
