# STATUS-vir row 529: zlib `adler32_z` intake — which constructs T lacks — predictions, pinned BEFORE clang or T runs on it

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`. Row 512 chose `adler32_z` (paper's survey §7 item 1).
The source is pinned: madler/zlib commit a28e8d5acad59823917e4e556a87584a803ac15e (`develop`, 2026-11-27), `adler32.c` blob
04b81d29bad1691878648d7ae1680726abd905e4 (`git hash-object` of the fetched bytes agrees), zlib licence (LICENSE.zlib beside it, in
object-ADLER/). **When this file is committed, no LLVM IR of adler32_z exists and T has not been run on it.** The writer read the C
source and T's code (tools/llvm2s1.py), nothing else.

## The objects (object-ADLER/, a new directory; brownfield/object/ is frozen and untouched)
- `adler32.c.upstream`, `LICENSE.zlib`: the fetched bytes.
- `adler32_z.c`: `adler32_z` alone, its macros as written, with zutil.h's names as plain C typedefs (`uLong` = unsigned long,
  `Bytef` = unsigned char, `z_size_t` = size_t, `Z_NULL` = 0, `ZEXPORT` empty). It is marked as altered, as the licence asks.
- `adler32_z.O0.ll`: clang with the frozen object's O0 command (object/CMD.txt).
- Two altered variants, for the census only (T stops at its first refusal): V1 without the `Z_NULL` test; V2 also with `buf`
  never reassigned (an index slot `i` and `buf[i]`). Neither is the function a proof would be about.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| AI1 | T refuses the function (rc 3). It refuses at the pointer slot: `ptr slot %buf.addr holds …, which is not a region base` (`buf++` and `buf += 16` store a getelementptr into the slot). | T's rc and message | rc 0, or another first refusal | blind |
| AI2 | V1 refuses at the same place as AI1. | T on V1 | another message, or rc 0 | blind |
| AI3 | V2 is ACCEPTED (rc 0) in `--layer` mode. Every other construct is inside T's layer subset: i64 add/sub without flags, `urem` by 65521, `lshr`/`shl`/`and`/`or` on i64, i8 loads zero-extended, an i32 counter, unsigned compares, loops. | T on V2 | any refusal | blind |
| AI4 | So adler32_z needs exactly TWO constructs new to T: (C1) a pointer slot whose offset moves, with its loads at (cap, offset + k); (C2) a pointer compared with null. Price: C1 about 40–80 lines of T plus selftest arms, with no new L1/L2 rule (S1 sees an int offset). C2 is about 10 lines: a region pointer is never null in T's (region, offset) model, so the test reads false. That is an assumption T makes and the safety triple's precondition (a capability) must carry. | the census's own list | a third construct, or C1 needing an L1/L2 change | blind |

**Default after scoring:** if AI4 holds, row 529's next act is T's C1/C2 change (its own row, red first). Rewriting the C (V2) is
NOT taken: a proof about V2 is not a proof about zlib's function.
**What would show this file wrong:** a row edited after the IR exists.
