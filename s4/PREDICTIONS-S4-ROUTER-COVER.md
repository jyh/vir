# PREDICTIONS — test worlds for the router's branches that no world takes

Pinned 2026-12-19, off aa6bd905, before any world of the second population is generated.

**Why.** A non-author read of the router's test found that its 1,165 worlds leave branches untaken: all 164 expected FAULTs stop at one load,
and some additions never overflow. A jump that always goes one way could be wrong in the other, and the test would not know.

## What is measured already
`cover_router.py` is a small x86-64 interpreter in Python. It runs the compiled listing on a world from `run_router.c`'s start state, and
records which way each conditional jump goes. On the 1,165 worlds it gives the status and the cells of `S4-ROUTER-EXPECTED.tsv`, 1,165 of
1,165. The router has 97 conditional jumps. On these worlds, with full room, 22 go both ways and 75 go one way. The 75 are:

| how many | which | can any input take the other way? |
|---|---|---|
| 26 | the tests for room, which jump to RES | only with less room; a first trial on part of the worlds took 24 of them |
| 34 | the two halves of 17 index checks whose index is a literal (0 to 14) | no: the index is the same in every run |
| 2 | a compare of a literal 0 with 0 | no |
| 5 | instructions 378, 444, 453, 459, 461 | no, see below |
| 8 | instructions 353, 384, 386, 593, 598, 603, 685, 690 | yes |

**The five that no input takes.** 378 and 444 ask whether 83 + sender overflows. Before them 4 · sender did not, so the sender is within 2^61 of 0. 453
asks whether tokens − 1 overflows, after the test that tokens is positive. 459 and 461 check the index of the store to the bucket, which is the
index that the load just passed. These are arguments, not proofs.

**The two room tests** that the trial did not take are at 220 and 314. They ask for 16 bytes of STACK, at the same depth as the test at 126,
which comes first.

## The second population
168 worlds, in a file of its own with its own table. The first population does not change. Every world is a frame with random filler (as in
the first), LEN 24 and the magic bytes. The ones below are aimed. A wire cell may hold any 64-bit number.

- **Class b, the bucket load's index (104 worlds).** The sender is out of range, and the topic is chosen so that the ACL index is inside the region, at
  a cell that holds 1. Senders 4, 5, 7, 16, 1000, 2^32 − 1, −84, −85, −1000, −2^40, eight worlds each: the bucket index is outside, at or beyond both
  ends. Senders −1, −10 and −83, eight worlds each: the index is inside, at a cell that is not a bucket.
- **Class s, the sums (64 worlds).** Sender and topic are each read as a0 + (a1 · 2^8 + (a2 · 2^16 + a3 · 2^24)). For each of the three additions, for
  sender and for topic, and for each sign: the sum leaves the signed 64-bit range, and its value modulo 2^64 is a legal sender or
  topic where that is possible. So a router without that one test would go on and answer something else. 12 kinds, four worlds each. Then the
  addition 67 + (4 · sender + topic): the sum in the brackets is 2^63 − 68, which is the last value in range, and 2^63 − 67, 2^63 − 2 and 2^63 − 1, four
  worlds each.

## Predictions
- **RC1.** The processor agrees with the Lean source on 168 of 168: status, the capability's two words, and all 87 cells, with the
  same checks as the first population. So does the interpreter.
- **RC2.** By the Lean source: 84 FAULT, 24 DONE, 60 OVF.
- **RC3.** With both populations at full room and the five worlds of the committed room run at every room, the 97 jumps are: 30 both ways at
  full room, 24 more with less room, and 43 one way. The 43 are the 34, the 2, the 5 and the 2 named above, and no other.
- **RC4, the controls.** Each of the 8 jumps in turn is replaced by a no-op of its length in a copy of the image. On the first population the
  processor's table does not change, for each of the 8. On the second it changes in at least 4 worlds, for each of the 8.
- **RC5.** The first population's tables do not change, and `s4-router.sh` still ends `ok`.

## Limits known now
- Both ways at each jump is a small thing to ask of a test. It is not every path, and it is not every pair of values.
- That the 43 cannot go the other way is argued, not proved. The theorem covers those inputs whatever the test does: `router_at` is for every world in
  range.

## Addendum, pinned the same day after the 168 worlds ran and before the 24 below exist
**RC3 is false as pinned: 28 jumps go both ways at full room, not 30.** 685 and 690 stay one way. The page took them for the topic's sums, by their place
in the listing. They are the sums of the magic word, cells 3 to 6, which is read by the same formula. The topic's are 593, 598 and 603, and the
sender's went both ways already. RC4 is false for the same two jumps: without them, no row changes in either population. RC1 and RC2 hold for the 168.

**Class m, the magic word's sums (24 worlds),** added to the second population, which is then 192. The six kinds of class s, on cells 3 to 6: an
addition leaves the signed range, and the sum modulo 2^64 is the magic word where that is possible. Four worlds each. Sender and topic are legal.

- **RC1a.** The processor and the interpreter agree with the Lean source on 192 of 192. The rows of the 168 do not change.
- **RC2a.** 84 FAULT, 24 DONE, 84 OVF.
- **RC3a.** 30 both ways at full room, 24 more with less room, 43 one way, divided as the table above says.
- **RC4a.** RC4, for each of the 8 jumps. For 685 and 690 the rows that change are in class m.
