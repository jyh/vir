# PREDICTIONS — streams for the branches of DEFLATE that no stream takes

Pinned 2026-12-19, off ae51a65a, before any stream of the second population is generated.

**Why.** S4's test runs the compiled DEFLATE program on 313 streams. A jump that goes one way in all of them could be wrong in the other, and an entry of a
table that no stream reads could hold anything. The router's test had such gaps (`RESULTS-S4-ROUTER-COVER.md`), and the DEFLATE page names some.

## What is measured already, on the 313 streams (both readings, 626 runs)
`cover_deflate.py` sends each conditional jump of the image through a stub that marks which way it goes, and runs that image on the processor. The stubs
change no register and no flag, and the 626 results are those of the plain image. The program has 1,840 conditional jumps, and the driver loop has one.

| how many | which | on the 313 streams |
|---|---|---|
| 959 | to the FAULT exit: an index below 0 or too large, a test value that is neither 0 nor 1 | never taken |
| 236 | to the OVF exit | never taken |
| 493 | to the RES exit: the room checks | taken only with less room, and then 16 of them |
| 19 | the end of the loop that keeps a call's result | both ways |
| 28 | at seven places, a function's number compared with 0, 1, 2 and 3 | one way, or not reached |
| 105 | the `if`s of the source program | 95 both ways, 10 one way |

- **The 1,195 to FAULT and OVF.** `S4D.deflate_at` proves that the run reaches the answer, or leaves with RES. So before the answer no input takes one.
- **The room checks.** A check fails only in a run where it asks for more room than every check before it. `cover_router.py`'s interpreter finds 16 that do so, on 16
  small streams; the processor, run on them at each of 56 rooms, takes the same 16.
- **The 28.** Each place calls one function in every run.
- **The ten `if`s**, by place in the listing: 1766 (a stored block's header that ends at a byte boundary), 3007, 8487 and 9976 (the output limit, for a stored
  block, a literal and a copy), 5373, 5584 and 5626 (the code sets that are incomplete and allowed, or incomplete with one code of length 1), 10932 (more
  than 30 distance codes), 8159 and 9436.
- **8159 and 9436 no input turns.** 8159 asks whether the bits read so far are at least the first code of their length. They are: canonical codes are assigned in
  order, and a value below the first code would have matched at a shorter length. 9436 asks whether a distance symbol is at least 30, and no set has more
  than 30 symbols. These are arguments, not proofs.

**Wrong programs.** Each of the 152 jumps that are not to an error exit is fixed, never taken or always taken: 304 wrong programs. For 47, no stream goes where the
jump is wrong. Of the other 257, the streams see 243, and **14 give the right answer on all 626 runs**: 3226n 5087t 5234n 5321t 5343t 5552n 5571n 5584n 5613n
5626n 6183t 6444n 13544n 14149n (n: never taken, t: always). For example 3226n is a program that stops after the first stored block.

**Wrong tables.** Each of the 137 constants that `run.c` writes is made one too large, in turn. 112 are seen on the repaired reading. 25 are not: the
base and extra bits of length codes 263, 276 and 278 and of distance codes 1 to 8 and 14, and the base of 10.

## The second population
`deflate_streams.py` makes it, 167 streams, built bit by bit, with no compressor. Each has its OUTMAX, and the author's verdict for both readings.
- **a** (8): a stored block whose header ends at each of the eight bit positions. **s** (4): blocks after a stored block. **o** (16): the output limit at 0, one
  below, at and one above the size, at each place that tests it.
- **d** (20): dynamic blocks that zlib's compressor does not make: one distance code, none, incomplete and over-subscribed sets, 286 and 30 codes, and more.
- **b** (4): the fixed codes that stand for nothing. **l** (29) and **v** (30): each length code and each distance code at its least and its greatest extra bits, over noise.
- **f** (30): each distance code one byte too far. **c** (26): copies that run into their own output, at distances 1 to 26.

## Predictions
- **CS1.** On the repaired reading the program agrees with zlib 1.4 on 167 of 167: accepted with the same bytes, or rejected. zlib has no output limit, so a stream
  whose output is longer than OUTMAX counts as rejected.
- **CS2.** On both readings, 334 runs, the program agrees with the Lean source (`VIRDeflate.run`, evaluated): verdict, size and bytes. And its reason code
  matches the source's words one to one. The theorem says nothing of the reason.
- **CS3.** The author's verdicts and reason codes are right, 334 of 334: 109 accepted on the repaired reading, 11 on the literal one.
- **CS4.** The eight `if`s go both ways: 103 of 105, all but 8159 and 9436. The FAULT, OVF and `tag` rows stay one way. The room checks that can fail stay the same 16.
- **CS5.** Of the 304 wrong programs, both populations together see 260. For 39 no stream goes there: 37 at the 28 tests of a function's number, and the two at 8159
  and 9436. Five are not seen: 5571n, 5613n, 6444n, 13544n, 14149n.
- **CS6.** Those five are right programs. 13544n and 14149n call function 2 for function 3, and the two are the same code. In the others, the test that is fixed
  matters only for a set with no codes, or for one that cannot come there.
- **CS7.** The second population sees 137 of 137 wrong constants.
- **CS8.** Nothing existing changes: no file of the first population, of the image or of the proofs.

## Limits known now
- Both ways at each jump is not every path, and one wrong value per constant is not every wrong value.
- The stubbed image is not the proved program. It tells where the plain image goes, because the two give the same results.

## Addendum, pinned the same day after the 167 streams ran and before the ten below exist
**CS7 is false as pinned: the second population sees 133 of the 137 wrong constants.** The four are entries 0, 1, 2 and 18 of the order table, the places of 16, 17,
18 and 15. No stream of the population uses the repeat codes 16, 17 and 18 or a code of 15 bits, and the page did not ask that. The first population sees
the four, so no wrong constant gets past both. CS1, CS3, CS4 and CS5 hold for the 167. CS2 has not run yet.

Ten more streams, class **r**, all dynamic blocks: the repeat codes 16, 17 and 18 at their least and greatest counts (six); a repeat that runs from the first set into the
second; one that ends at the last length, and the same one length too long, which must be rejected; and a set with codes of 1 to 15 bits.

- **CA1.** CS1, CS2 and CS3 for 177 streams and 354 runs: 118 accepted on the repaired reading, 20 on the literal one.
- **CA2.** The second population sees 137 of 137.
- **CA3.** The rows of the 167 do not change, and the numbers of CS4 and CS5 stay: 103 `if`s and 16 room checks; 260 seen, 39 not reached, and the same five.
