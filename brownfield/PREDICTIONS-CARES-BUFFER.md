# PREDICTIONS-CARES-BUFFER: what the buffer holds when the checked c-ares writer ends in FAULT (row 1095)

Written 2026-12-22 by the 333rd vir head, on local branch `brownfield-p1dom`, before the first build of any of it. The price and the design: `PRICE-CARES-BUFFER.md`, with the start put in by row 1096.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**The sentence to prove.** Call the checked writer as in `wvc_ran_name`. Where the bytes that `enc` writes for the name do not fit the buffer, the machine ends in FAULT, and each of the buffer's cells holds the byte that `enc` has in its place. With what is proved, every cell of the two buffers, the 512 cells in front and any number behind, up to 2^20, is then known after every call.

| id | prediction |
|---|---|
| BU1 | `Brownfield/Rising.lean`, which names no program, is green in at most three builds: `step_up`, `refused_at`, `small_fills`, on propext, Classical.choice and Quot.sound at most. |
| BU2 (it can fail) | The kernel says yes to the writer (`wv_rises`): its body read once for the start and once for each of the tags 1 to 32. A script that reads the text says so too; the kernel reads the term. |
| BU3 | `wv_fault_full`: on `wv_fault_small`'s premises, that run of the source, at its fault, has `enc`'s first Lq bytes in the Lq cells. |
| BU4 | `wvc_ran_full`: on `wvc_ran_name`'s premises, word for word, the end of `wvc_ran_name` with the buffer's cells in the FAULT case; the old end follows from the new. |
| BU5 | A closed call: `\.` in the two cells that 1.11.0 allots, FAULT, and the cells hold 1 and 46. They held another pattern before. |
| BU6 | Three reds, one error each: the claim with the bytes moved by one cell; the reading with the start read like every other tag; the reading of a body in which one call behind a store hands on the index as it is, claimed to be `idx 1`. |
| BU7 | No Lean file that was there is edited, no heartbeat limit raised. |
| BU8 | *Known:* the runs of `s4/`, judged with the buffer too: 20,244 of 20,244 (row 1096). |

At most 6 builds, the reds counted as one; a stop after the third build of `Rising.lean`.

## What would show it wrong
- An index that is made with another primitive than `add` and `sub` of a known number: the reading would refuse the writer.
- A load of the buffer in front of its store, refused where the store would not have been: it is at the same index, so nothing is lost; the reading asks it.
