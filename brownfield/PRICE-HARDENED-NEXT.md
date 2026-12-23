# STATUS-vir row 741: the NEXT hardened intake, and the plain list's ungrounded headlines — a PRICE (no Lean)

Written 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, after rows 738–740 (the c-ares set hardened through
x86, its version theorem witnessed, every hardened headline grounded). Nothing here is a prediction.

## Measured (every figure re-derives from the command named; scratch only)
- **Hardened coverage:** of the plain x86 list's programs (HEADLINES-BROWNFIELD-X86.tsv, 32 rows), only c-ares has hardened twins
  (HEADLINES-BROWNFIELD-X86-HARDENED.tsv, 6 rows, all GROUNDED at c1dc547).
- **The poison census per program**, T's print at `--layer --no-default --cap-var` plus the hardened mode `--movechk --poison-join
  --movechk-formed` (row 733), then tools/poison_census.py. (strlcpy's and sudo's recorded commands are these flags with
  `--movechk`; adler's recorded command lacks `--movechk`; crc32's and sum_copy's recorded flags were not found in a PREDICTIONS
  file, so these two are the census at the flags named here.) 0 `FAULT` in every print.

  | program (object) | blocks | poison statements | loads | max in one block |
  |---|---|---|---|---|
  | sum_copy (object/sum_copy.O0.ll) | 6 | **2** | 4 | 2 (block 4) |
  | strlcpy (object-STRLCPY/strlcpy.O0.ll) | 15 | **4** | 12 | 2 (block 3) |
  | sudo unescape_packed (object-SUDO) | 12 | **7** | 20 | 2 (block 9) |
  | sudo unescape_one_m2 | 9 | **8** | 20 | 2 (block 8) |
  | sudo unescape_packed_fixed | 18 | **8** | 23 | 2 (block 12) |
  | adler32_z (object-ADLER) | 30 | **37** | 78 | **16 (block 18, the DO16 unrolling)** |
  | crc32_z_V1 (object-CRC32) | 9 | **512** | 1,792 | **510 (block 4)** |
  | c-ares writers, for scale (row 738) | 33 | 14 | 37 | 1 (each of 14 blocks) |
  (Two sudo prints have one more load at −1 than statements: a movechk probe at −1, which takes no fact, as the c-ares probes.)
- **The plain list's 25 UNGROUNDED headlines** (census at c1dc547): adler_x86, crc32_x86, strlcpy_x86, sumcopy_x86, the sudo set
  (unesc_x86, unesc_m2_x86{,_value}, unesc_p1_x86_value, unesc_x86_vT, unesc_item5_x86, unesc_x86_of_gen), crc32_x86_of_gen,
  strlcpy_x86_of_gen, compile_x86{,_proved}, and the early typed probes (land_x86_{proved,proved',concrete,run,run11},
  u32_add_x86_{proved,proved',concrete,concrete5,run}). A whole-repo `git grep -w` (scratch script) finds every one of them
  named in code except the two `_of_gen` corollaries of crc32 and strlcpy, so they are APPLIED inside other proofs; what none has is
  a closed application in an `example` or probe that the census can follow. The census's population is brownfield's search
  directories only (its stated LIMIT): compile_x86 and compile_x86_proved are also named in s3/ and k7/, which it does not read.

## The price
1. **sum_copy, hardened (recommended first):** 2 statements; stage 0 is one byte fact per read by row 738's pattern; stages 1–4a
   renames. **5–9 logs.** It confirms the pattern outside c-ares at the smallest cost.
2. **The sudo trio, hardened, and its version theorem (unesc_item5_x86's twin):** 7–8 statements per program, the c-ares
   shape (three programs and a composition with a witness and main side). **25–45 logs.** The second CVE story hardened.
3. **strlcpy, hardened:** 4 statements; **6–10 logs**; row 614 parked its T-rule validation set, which this does not touch.
4. **adler, hardened:** 37 statements, 16 in the DO16 block: the seat's cards (two DO16 trips timed out in
   one theorem) make block 18's 16 facts the named risk. **20–40 logs**, after a design note on block 18.
5. **crc32, hardened:** 512 statements, 510 in one block (the table reads): NOT priced by this pattern; it needs a design (one
   table-read fact for all 256 entries, or a T rule) before a price.
6. **Grounding the 25 plain headlines:** a closed application per program at its existing concrete input where one exists (rows
   727/740's form), the census re-run after each. **10–20 logs** over the programs; the compile_x86 pair first checks whether the
   s3/k7 mentions are closed applications (then a wider census, not a new witness, is the fix).

**Recommendation:** take 1 (sum_copy) now; queue 6 (grounding) and 2 (sudo) behind it; 4 and 5 wait for their design notes.

## ADDENDUM 1 — CORRECTIONS to items 4 and 5 by their design notes (2026-12-05, the 179th head)
- **Item 4 (adler):** 35 statements at the cv chain's own flags (`--cap-var --poison-join`), not 37 (DESIGN-ADLER-HARDENED §1);
  DONE as row 748 in 13 logs (RESULTS-HARDENED-AJ-0 … AJ-3).
- **Item 5 (crc32):** the table above counts a `--movechk` term (1,792 loads, 512 statements); the crc32 chain through x86 is over
  `TL_crc32_cv`, whose flags are `--cap-var` (derived by reprint), and its hardened twin `--cap-var --poison-join` has **9
  statements, one per byte read of buf** (block 4: 8, block 7: 1); the table reads take none (DESIGN-CRC32-HARDENED §1). So item 5
  IS priced by this pattern: **12–16 logs** (DESIGN-CRC32-HARDENED §5).
