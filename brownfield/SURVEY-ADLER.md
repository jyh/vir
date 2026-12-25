# STATUS-vir row 529: zlib `adler32_z` intake — scored (PREDICTIONS-ADLER-INTAKE AI1–AI4)

Scored 2026-12-01 by the 115th vir head on local branch `brownfield-layer`. The predictions (48f9876) precede every IR file. The
writer is also the runner. **A non-author read is OWED.** Every figure below reproduces from object-ADLER/ by CMD.txt.

| id | measured | verdict |
|---|---|---|
| AI1 | T on `adler32_z.O0.ll`: rc 3, `REJECTED …: ptr slot buf.addr holds incdec.ptr, which is not a region base` (T-adler32_z.out). | **HOLDS** |
| AI2 | T on V1 (no `Z_NULL` test): rc 3, the same message (T-adler32_z_V1.out). | **HOLDS** |
| AI3 | T on V2 (buf never reassigned): rc 3, `outside the first subset: %arrayidx15 = getelementptr inbounds nuw i8, ptr %16, i64 %17`. clang 21 marks a gep with an unsigned (size_t) index `nuw`; sum_copy's index was a sign-extended int32, so its gep had no `nuw`. With only ` nuw` stripped from V2's 34 gep lines (census only, CMD.txt), T ACCEPTS: rc 0, 29 blocks, ptr_slots `{buf.addr: buf}`. | **FALSIFIED** (one construct more) |
| AI4 | Three constructs are new to T, not two: C1 a pointer slot whose offset moves, C2 a pointer compared with null, and **C3 the `nuw` flag on getelementptr**. Nothing else in adler32_z is outside T's layer subset. That includes i64 add/sub, `urem` by 65521, the shifts, `and`/`or`, i8 loads, the i32 counter, unsigned compares and the loops. | **FALSIFIED** (3, predicted 2) |

## The price (AI4's, with C3 added)
- **C1, a moving pointer slot**: about 40–80 lines of T, with selftest arms. The slot holds (region, offset); a store of a gep on
  that slot's own pointer updates the offset; loads go through (cap, offset + k). No L1/L2 rule is new (S1 sees an int offset).
- **C2, a null compare**: about 10 lines. A region pointer is never null in T's (region, offset) model, so `icmp eq ptr p, null`
  reads false. That is an assumption T makes, and the safety triple's precondition (a capability for `buf`) must carry it.
- **C3, gep `nuw`**: about 2 lines and one selftest arm. `nuw` makes the gep poison when its offset wraps unsigned. T computes
  the offset exactly, and the safety triple proves every offset in [0, len), where no wrap can occur. So T may accept the flag
  and drop it, as it accepts `inbounds`. The equivalence edge, not T, is where that is checked against the binary.
- **Total: one T row, about 100 lines with arms, red first.** No Lean is new before the lift.

## Also seen (not predicted, recorded)
- V2's acceptance line reports `undef_passed` for slots `n` and `retval` on four edges. In `--no-default` mode T passes the
  placeholder for a slot that some path into a block leaves undefined. Whether anything reads those values on those edges is NOT
  checked here. The T row reads it before any lift.

## Decision (row 512's "wrong if", re-read)
Row 512 chose adler32_z unless T needs constructs that cost more than strlcpy's. strlcpy (survey item 2) also walks its
buffers by pointer increment (C1) and returns a pointer difference, so C1 is owed either way. adler32_z STAYS first.
**Next: T's C1–C3 as one row, red first, then row 530.**
