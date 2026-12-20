# PRICE-STEPS-CRC32-J — a step bound for crc32_z's HARDENED term (STATUS-vir row 1026)

Written 2026-12-20 by the 309th vir head, BEFORE any line of an instance for it. Nothing here is proved; it is a price read off one
printer run. The program is the term `crc32_x86j_reaches` is about, `lower2T Γcj (eTyj …)`: zlib's crc32_z translated by T with
`--cap-var --poison-join`. Row 992's bound, `crc32_x86_steps` (within 22,247 + 939 · len steps, StepsCheck's one-word checker), is
about the same function's plain term.

## What the printer shows (probes/steps2/CrcJPaths.lean, log bf-1307; census by crcj_census.py, its output crcj_census.out)
- CrcJPaths.lean is CaresPaths.lean with the import, the namespace (and its `open`) and the printed terms changed by a script
  (kept in the seat's kit of row 1026; bf-1306 was its first cut, refused at the `open` of a namespace crc32_z's terms
  are not in). It prints the plain term, then the hardened one, each at `eTy… 1 100` with 4 entry words.
- **A control on the printer, by another axis than row 1025's C1:** no first printer ever printed crc32_z, but row 992's proved
  claims (X86CvSteps.lean's `cvT`) carry the rates 939 and 3,146 a byte, and its header the trip prices, 7,512 a trip of 8 bytes and
  3,146 a byte (*"state the loop prices", corrected after the read, F9*). The census reads the same
  two cycles off the plain report: 3 -> 4 -> 3 at 7,512 and 6 -> 7 -> 6 at 3,146.
- **The hardened term:** the same 10 labels, calls, words and tests on the tracked words; added: 9 let-blocks (the byte test on a
  loaded buffer cell; the table's loads are not tested), with 9 FAULT leaves: 8 in label 4 (the 8-byte trip), 1 in label 7 (the
  last bytes). Label 4 costs 456 more (8 · 57), label 7 57 more; the cycles 7,968 a trip of 8 bytes and 3,203 a byte.

## What hardening costs, on this function
57 steps of the step price a tested byte, as on adler32_z (row 1025) and c-ares's count (row 1021): the per-byte rate rises from
939 to 996. (A difference of printed prices here; as two proved bounds it is a difference of upper bounds over different premises:
`hbyte` and the room.)

## Which checker
StepsCheck2K (row 1025): its let-block arm and FAULT leaf take the byte tests, and StepsCheck2's form "a claim with no rate takes
any word" lets a one-word table run on it with the second word free (row 996's NA4 showed StepsCheck2 itself accepts row 992's ten
claims so). StepsCheck, StepsCheck2 and StepsCheckL refuse every let-block.

## The price
1. The claims model: crcj_claims.py, which imports adlerj_claims.py's parser, exact prices, corner rule and fixpoint as they are and
   adds crc32_z's design (row 992's words and boxes; the rates read from the cycles). Its run on the plain report must give row
   992's table (a control); then the hardened table.
2. The instance X86CvjSteps.lean, its controls and the closed call (ClosedCvj.lean's call by mk_closed_steps.py), by a generator
   from mk_avj_steps.py with crc32_z's names: 3 builds, as rows 1020 to 1022 and 1025.

## Wrong if
The model's run on the plain report differs from row 992's table, a path of the hardened report holds a call or a store inside a
let-block, or a label's price differs from these when the model reads the same log.
