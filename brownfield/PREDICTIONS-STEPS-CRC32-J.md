# PREDICTIONS-STEPS-CRC32-J: how soon crc32_z's HARDENED term returns (STATUS-vir row 1026)

Written 2026-12-20 by the 309th vir head, after PRICE-STEPS-CRC32-J.md (7b64d704) and before any line of the generator or of the
instance. Every number below is read from `probes/steps2/crcj_claims.out` (crcj_claims.py on `logs/bf-1307.log`, the report
`TERM hardened`; re-run byte-equal); none is worked out by hand. crcj_claims.py imports adlerj_claims.py's parser, exact prices,
corner rule, least-a fixpoint and refusals as they are, and adds crc32_z's design (row 992's words and boxes) with the rates read
from the log's cycles.

## The control on the model, run before this pin
The same script on the PLAIN report (`crcj_claims_plain.out`) gives row 992's PROVED table (X86CvSteps.lean's `cvT`) entry for
entry: a = 22,162 · 1,284 · 21,570 · 20,575 · 19,436 · 3,987 · 2,909 · 1,655 · 1,655 · 436, the rates 939 and 3,146, the same
boxes, and the bound 22,247 + 939 · len that `crc32_x86_steps` states. That table was accepted by the kernel at row 992; the model
was written today. They agree on every number.

## The claims (crcj_claims.out)
- Row 992's shape: 10 labels, word 2 (len) at label 0, word 5 elsewhere; label 4 boxed at len ≥ 8, labels 5 and 6 at len ≤ 7,
  label 7 at 1 ≤ len ≤ 7. Rates read from the cycles: 996 a byte for the 8-byte trip (7,968 / 8), 3,203 a byte for the last bytes.
- Every a is row 992's. In Lean each claim is a two-word `Ent2` with the second word free (py = px, rate 0, every word), as row
  996's NA4 wrote crc32_z's claims for StepsCheck2.

## Predictions
- **NC1 (the checker).** StepsCheck2K's `labelsK2` accepts the 10 claims as written (no a raised), crc and len left as variables, by
  the kernel, at the first build that checks them. StepsCheck2K.lean is not edited (no diff from c559a6da).
- **NC2 (the start).** `NS2.start2` gives `some (82, 0, ofInt len, ofInt len)` with 4 entry words, as row 992's `cv_start`.
- **NC3 (the bound).** `crc32_x86j_steps`, on exactly the premises of `crc32_x86j_reaches` (TotalCvj.lean; the generator copies
  the binders from that file, and premises_same.py's new pair compares the two files, with the value theorem `crc32_x86j` as the
  near miss): within **22,247 + 996 · len** steps of the x86 model the machine holds the CRC-32 of the buffer (len read as
  `(BitVec.ofInt 64 len).toNat`, as row 992).
- **NC4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem and the closed call.
- **NC5 (the closed call).** `crc32_x86j_steps_at`, by mk_closed_steps.py's route from ClosedCvj.lean's `crc32_x86j_reaches_at`
  (namespace S2BX.WitT), green.
- **NC6 (builds).** At most 4 builds from the first after this pin to the closed call, controls included.
- **NC7 (controls, the model's lists; label-by-label evaluations in Lean).** CJX1 the rate 996 less 1 at labels 0, 2, 3, 4 refuses
  [3, 4]; CJX2 the rate 3,203 less 1 at labels 5, 6, 7 refuses [7]; **CJX6 StepsCheck2's own `refused2` refuses [4, 7]**, the two
  labels with a let-block.
- **NC8 (the comparison).** The hardened bound exceeds row 992's by exactly 0 + 57 · len: 57 steps a tested byte, as on adler32_z
  (row 1025) and c-ares's count (row 1021). The premises differ (`hbyte`; the room: 392 words and 2 frames against 258 and 1).
- **NC9 (word level).** On the 601 lengths the model computes, no exact price is over the bound (the largest difference is 0: the
  bound is reached at some length); exact over bound 0.9710 at 512 bytes, 0.9751 at 600. Nothing is measured on machine code.

## The route
`probes/steps2/mk_cvj_steps.py` writes X86CvjSteps.lean (the table from crcj_claims.out; the premises copied from TotalCvj.lean; the
proof row 992's, its names mapped by a counted replacement list) and X86CvjStepsCtl.lean; mk_closed_steps.py a `crc-j` mode;
premises_same.py a `crc-j` pair; RESULTS-STEPS-CRC32-J; the non-author read of row 1025 is asked to cover this row too, or its own.

## What would show it wrong
A label refused by `labelsK2`, a control red at other labels than named, a premise added to NC3, an axiom beyond the three.
