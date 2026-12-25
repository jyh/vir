# ERRATA — object-CARES (row 708), written beside the object, which is not edited

## E1 (164th vir head, 2026-12-04, found while pricing row 709): the writer's `len` is `int` in 1.11.0 and `size_t` in 1.12.0
- **The reading:** `ares_create_query.c.cares-1_11_0.upstream:91` is `int len;` (blob a34dda7d); `…cares-1_12_0.upstream:91` is
  `size_t len;` (blob 7f4c52d4). The writer's LINES (:155–192 / their 1.12.0 twins) are identical up to `free (buf)`, which is
  what step 1 checked; the declaration of the counter they use is outside that range, and it differs.
- **What the object holds:** cares_encode.c is cut from the 1.11.0 blob, so its `len` is `int` (cares_encode.c:23). It is
  1.11.0's writer exactly, and 1.12.0's writer only where the two agree.
- **Where they agree:** `len` counts one label's bytes, from 0, and is tested `> 63` only after the label's scan. For every
  name whose labels are all under 2^31 − 1 bytes the two counters hold the same value at every step, so the writers write the
  same bytes and return the same value. Every name in rows 708's censuses is under 70 bytes, so **no measured verdict moves**
  (RESULTS-T-CROSSMOVE, RESULTS-CARES-NATIVE).
- **Where they differ:** on a label of 2^31 − 1 bytes or more, 1.11.0's `len++` overflows a signed int (undefined behaviour in C;
  T's layer term faults at the `add nsw`), and 1.12.0's wraps silently (size_t). In 1.11.0 the WRITER's overflow is unreachable:
  its 255-byte MAXCDNAME check (:129) runs on the count, before the allocation (:133) and the writer (:166). But 1.11.0's COUNT
  uses the same `int len` (:106, one `len++` per byte of the whole name), so on a name of 2^31 − 1 bytes or more the count itself
  overflows before :129 (cares_count.c:22 carries that `int`). 1.12.0's MAXCDNAME check runs AFTER the writer (:191), so nothing
  before 1.12.0's writer bounds a label, and its `size_t` keeps it defined. D6 dropped both checks (extract_cares.py D6), so in the
  narrowed objects the int overflow is reachable in p1's count and writer and absent from p2's real writer.

## The sentences this makes false as written, found by a census of the tree, the seat and the bus (each sentence left in place; the object and the pinned file are not edited; both RESULTS files, cares_native.py's docstring and the STATUS row carry a pointer here)
| where | the sentence | its corrected reading |
|---|---|---|
| extract_cares.py:12 docstring; :92, the header it writes into cares_encode.c:17 | the writer is "identical in both versions up to `free`" / "cares-1_12_0 differs only by `free (buf)`" | its lines are; its counter's TYPE is not (E1) |
| PREDICTIONS-CARES-NATIVE.md:9–10 (pinned) | "the one writer … identical in both versions up to `free`" | 1.11.0's writer, equal to 1.12.0's on labels under 2^31 − 1 bytes |
| tools/cares_native.py:3 docstring | "a SIZE function and the one writer" | the same, as an instrument: p2's run uses 1.11.0's writer |
| RESULTS-CARES-NATIVE.md:22, :32 | "c-ares's fix changes only the SIZE; the writer is the same function"; "the writer is shared" | on this population, yes; in general the fix also changes `len`'s type, so item 5 at L2 needs a domain clause (labels under 2^31 − 1 bytes) |
| RESULTS-T-CROSSMOVE.md:48 | "identical in 1.11.0 and 1.12.0 up to `free`" | as above |
| seat STATUS-vir.md row 708 | "the fix changes only the size" | as above |
| the bus @126,666,765 (vir, row 708 DONE) | "c-ares's fix changes only the SIZE, and the writer is one function" | corrected on the bus by the post that cites this file |

## Consequence for row 709 (L2)
p2's L2 claims should be about p2's own code. Recommendation: extract **cares_encode_fixed** from the 1.12.0 blob (`size_t len`)
as a fourth object, with its own T term; then p2's safety needs no bound on a label, and p1's writer (this file's `int`) needs
z < 2^31 − 1 or is refuted at `\.` regardless. Item 5 at L2 is then stated on the domain the census could not reach: labels under
2^31 − 1 bytes.

## E1a (166th vir head, 2026-12-04, row 709 step 5): E1's WRITER boundary is off by one, and it is a COUNT, not bytes
- **The sentence (E1, "Where they differ", left in place):** "on a label of 2^31 − 1 bytes or more, 1.11.0's `len++` overflows a
  signed int". **FALSE as written** in two ways:
  - **at exactly 2^31 − 1:** `len` starts at 0 and the count loop runs `len++` once per counted byte, so a label counting
    2^31 − 1 leaves len = INT_MAX with no overflow; the first overflow is at a label counting **2^31** (T: `chk addNsw .w32`
    at len = 2^31 − 1). PROVED by the green of row 709 step 5 (bf-380): `Brownfield.CP.cares_p1_value` holds on
    `labsLt (2^31)`, every reached label counting UNDER 2^31; the bound is read at block 14's fit and block 16's signed test
    only. tools/cares_labs_check.py shows the clause EXACT at scaled bounds (the model's overflow is at count = B).
  - **bytes against a count:** the count applies escapes (a `\x` pair counts one), so a label of 2^31 or more BYTES whose escapes
    bring its count under 2^31 does not overflow. The domain is stated on the count (`lab`'s length).
- **What stays true:** E1's "labels under 2^31 − 1 bytes" (this file :10, :25, :27, :35–36; RESULTS-CARES-NATIVE:30;
  cares_native.py:5) is a SUFFICIENT domain, inside the exact one, so those sentences are not wrong; the exact domain is the
  count under 2^31 over the labels the scan reaches (`labsLt`, GreenCaresP1V2).
- **The COUNT's sentence (E1 :16, "on a name of 2^31 − 1 bytes or more the count itself overflows") is a different claim and is
  NOT proved here.** A READING of cares_count.c (len = 1, one `len++` per counted byte, one more unless the name ends in '.')
  says the count overflows from 2^31 − 1 counted bytes, or from 2^31 − 2 when the final `len++` runs, and not on a name whose
  escapes bring its count below that: also a count, not bytes. Owed to row 709 step 6 (p1's count's value), where it is checked.
- **Census of the false sentence's copies** (desk ADZ; the tree by `git grep -F`, the seat by `git grep -F`, the canonical bus
  flattened by whitespace, each with a positive control on "labels under 2^31 − 1" that found 3 on the bus): the writer sentence
  occurs in this file (:13), in PREDICTIONS-CARES-ITEM5 (IT4, which quotes it to predict this addendum) and in the seat's
  STATUS row 709 (which quotes IT4); 0 copies on the bus; nowhere else.

## E1b (166th vir head, 2026-12-04, row 709 step 6 S6b): E1's COUNT sentence is FALSE as written; the boundary is a count
- **The sentence (E1 :16, left in place):** "on a name of 2^31 − 1 bytes or more the count itself overflows before :129".
- **PROVED by S6b's green (bf-389, `Brownfield.CK.cares_count_value`):** cares_count's `int len` returns cntK = 1 + lc s + (1 unless
  the name is empty or its last byte is '.'), where lc counts an escape pair once, on the domain cntK < 2^31. tools/cares_count_check.py
  shows the domain EXACT at scaled bounds: the count overflows iff cntK ≥ 2^31. The bound is read at exactly the two `len++`
  sites (blocks 5 and 9; red R1 fires at block 5's).
- **So the sentence is false in two ways:** the overflow starts at 2^31 − 2 COUNTED bytes when the final `len++` runs (a name not
  ending in '.') and at 2^31 − 1 when it does not; and a name of 2^31 − 1 or more BYTES whose escape pairs bring its count below
  that does not overflow.
- **Census of copies (flattened; the tree, the seat and the canonical bus):** E1 :16 itself, E1a above (which quotes it as owed)
  and PREDICTIONS-CARES-COUNT-VALUE SK2 (which quotes it to predict this addendum); 0 in the seat, 0 on the bus.
