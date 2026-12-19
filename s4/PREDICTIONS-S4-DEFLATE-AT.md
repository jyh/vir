# PREDICTIONS — the DEFLATE theorem at the addresses S4 uses

Pinned 2026-12-19, off 61d8b01f (the branch of the router's theorem at its addresses), before any line of `DeflateAt.lean` is written
or elaborated, and before any line of the start-image check.

**Why.** `RESULTS-S4-DEFLATE.md` has two limits that this row is about.
- *No single theorem covers the whole statement.* One theorem goes from the source program to the x86 model, another from the source
  program to the meaning of DEFLATE. No theorem composes the two, and none is instantiated at the addresses used there.
- *The C loader is trusted, and a right answer does not vouch for it.* Seven wrong start states gave zlib's answer on 313 of 313 streams.

Nothing proved is edited, and no file of `k7/` or `deflate/` changes. The new Lean file is `s4/DeflateAt.lean`, elaborated in the `k7/`
project by `emit.sh`.

## What was known when this was pinned
Read in their sources: `K7.deflate_x86_NS`, `VIRDeflate.Step.correct` and the proof of `fwd_of_bodies` (deflate/VIRDeflate/Correct.lean),
and the closed instance in `k7/probes/KSWit.lean`. That instance is for the empty input at other addresses, with every instruction 15
bytes long; its code is 193,531 bytes by its probe. `RouterAt.lean` is the pattern for the layout. Nothing of this row was tried.

**RES stays.** `K7.deflate_x86_NS` does not exclude the out-of-room exit. Four functions of the compiled program make calls that are not
tail calls, so the room needed grows with the depth of the calls, and no proof bounds that depth (`compiler/DECLARATIONS-DRIVER.md`,
Addendum 9). This row does not try to. Every statement below has the RES alternative.

## The layout, `layD`
It is the start state of `run.c`, with the two rooms as variables, in bytes.

| field | value |
|---|---|
| code base, loop head H, loop exit X | 0x200000000000, 0x200001000000, 0x200001001000 |
| `envTop`, `env0` | 0x200100010000, 0x20010000fff0 |
| `envLo` | `env0` − er, with er at most 65,520 |
| `rsp0` | 0x20011000fff8 |
| `stkLo` | `rsp0` − sr, with sr from 16 to 65,528 |
| `ret0` | H + 5 |
| `buf`, `bufN` | 0x200120000000, 512 words |
| `cb` | 0x200130000000 |
| region | n + OUTMAX + 3,626 cells at 0x200200000000, so the capability is p = 4399120252928 |
| `stubRet` | the code base + the size of the stub's head |

The instruction lengths are a variable: any function from operations to 1 … 15. The program is `lower3`'s code at the code base, and the
driver loop at H.

## The theorems
The input is any byte string of fewer than 2^32 bytes, OUTMAX is below 2^32, the reading is either one, and the machine is any one in
`AtHead` on that layout, for `initStore` of that input.

- **`layD_ok`**: the layout premise `Lay3.Ok`.
- **`start_exists`**: for every input, OUTMAX, reading and rooms, a machine in `AtHead` exists.
- **`start_cells`**: in every such machine the word at 0x200200000000 + 8 i is `initCell` i, for every cell i of the region, and
  **`initCell_rest`**: `initCell` is 0 outside 2080 + n first cells and the 137 table cells that end the region.
- **`deflate_at`**: for some number of steps, the machine
  1. is at H again, and its memory holds the answer of `VIRDeflate.run` (the specification of DEFLATE) for that input, or
  2. is at X with the status RES in the control block.

  "Holds the answer" is what `run.c` reads. If the specification accepts with output o: cell 0 is 98, cell 3 is the length of o,
  that length is at most OUTMAX, and cell 2080 + n + i is byte i of o, for every i. If it rejects: cell 0 is 99.
- **Closed instances**, every premise discharged, at lengths "15 for every instruction" and full room: the three bytes 4b 04 00, which
  decode to the one byte 61 ("a"), and the one byte 07, which is rejected.

**Not claimed.** RES is not excluded. The theorem says that the machine gets to H with the answer, not that the answer is still there at
every later step. It gives no number of steps. The reject reason (cell 14) is not mentioned.

## Predictions
- **DA1.** `DeflateAt.lean` elaborates with `saltbuild EXIT=0`. Every theorem above depends on no axiom outside propext, Classical.choice
  and Quot.sound.
- **DA2.** The kernel evaluates the number of instructions with the lengths a free variable: 14,173, SF2's figure. If it does not, the
  fallback is a structural bound on the size (as `BytesBound.lean` in the brownfield tree does), and DA2 is FALSE.
- **DA3.** No premise is added to the statements above, and no bound is moved.
- **DA4.** A script reads the addresses from `run.c`'s `#define` lines and the layout from a line that `DeflateAt.lean` prints. The twelve
  numbers are equal: code base, H, X, `env0`, `envTop`, `envLo` and `stkLo` at full room, `rsp0`, `buf`, `bufN`, `cb`, region base.
- **DA5, the start image.** `run.c` is compiled unchanged but for one macro, which dumps the memory when the parent stops the child, and is given
  a driver image that stores the registers it finds at H instead of calling the program. So what is read is what the program would
  have met. For each of the 626 runs of S4 (313 streams, both readings, OUTMAX 2^26), these are `AtHead`'s: rip, r14, rbx, r12, rsp; the two bounds in the control block; the two words
  of the capability; and all n + 2^26 + 3,626 cells of the region, where the Lean side prints `initCell` where it is not zero and
  `initCell_rest` covers the rest. Predicted: 626 of 626.

## Controls
**In the Lean file**, each one change to a scratch copy. The router's page showed that "and nowhere else" is easy to get wrong, so what is
predicted is the first declaration that fails, and the others that may are named.

| id | the change | where it fails |
|---|---|---|
| DM1 | H is at 0x200000001000, inside the code | the lemma that keeps the two pieces of code apart |
| DM2 | the region is at 0x200110000000, on STACK | `layD_ok`, at `stk_live`; the closed instances may follow |
| DM3 | the bound 15 on the lengths is dropped | the lemma that bounds the code's bytes; the closed instances do not need to fail |
| DM4 | the answer's 98 and 99 are exchanged | the lemma that reads the final store, not `deflate_at` |
| DM5 | `deflate_at` without its RES alternative | `deflate_at`; the closed instances may follow |
| DM6 | BUF is moved in a copy of `run.c` | DA4's script, naming `buf` and nothing else |

**In the C file**, each one change to a scratch copy of `run.c`. The first seven are the wrong start states that gave zlib's answer on 313 of
313 streams. The start-image check is predicted to name exactly the field in the last column, and nothing else.

| id | the change | named |
|---|---|---|
| DL1 | the ENV bound is 0 | the word at CB + 16 |
| DL2 | the STACK bound is 0 | the word at CB + 24 |
| DL3 | the STACK bound is rsp0 | the word at CB + 24 |
| DL4 | the region's length is 2^40 too large | the word at env0 + 8 |
| DL5 | rsp is 8 too low | rsp |
| DL6 | one entry of the distance table is 1 too large | that cell |
| DL7 | one entry of the length table is 1 too large | that cell |
| DL8 | one zero cell between the output and the tables is 1 | that cell |

The predictions do not price the proof. If a theorem cannot be proved as stated, that is the finding, and the page will say so.
