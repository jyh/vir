# STATUS-vir row 535: OpenBSD strlcpy, the stepper's second real function — the intake census (no T change, no proof)

Written 2026-12-01 by the 118th vir head on local branch `brownfield-layer`. The survey item is paper's O111 survey §candidates
item 2 (seat brief of 2026-12-01, the survey, line 179): "two buffers, a `size_t` countdown `while (--nleft != 0)`, a scan of
`src` to its NUL, a pointer-difference return. Adds a written buffer and an unbounded scan whose safety needs a caller
precondition (src terminated inside its allocation)." The object is object-STRLCPY/ (CMD.txt names its source, blob and command).

## T at f66750d on strlcpy.O0.ll
**REJECTED in all 8 modes, at the same place:** `ptr slot osrc holds 0, which is not a region base` (object-STRLCPY/T-strlcpy.out).

## The IR, read construct by construct against T (one function, 16 blocks by T's own parser)
| construct | where | T today |
|---|---|---|
| **C4: a pointer slot holding a COPY of another slot's pointer** (`const char *osrc = src;`: `%0 = load ptr, ptr %src.addr; store ptr %0, ptr %osrc`) | entry | **refused** (the first refusal above): a ptr slot may hold only a region base, or a gep of its own pointer (C1) |
| **C5: a pointer difference** (`src - osrc`: two `ptrtoint ptr … to i64` and `sub i64`) | if.end18 | **refused** (no `ptrtoint` rule); never reached today |
| two moving slots, src.addr and dst.addr (`*dst++ = *src++`, `while (*src++)`) | while.body, while.cond14 | C1 (row 531): accepted per slot |
| a STORE of an i8 through a moving pointer (`*dst++ = …`, `*dst = '\0'`) | while.body, if.then12 | accepted (a store at the slot's offset) |
| the countdown `add i64 %3, -1` (no nsw/nuw, size_t) | while.cond | layer mode only (default mode refuses an add without nsw) |
| `sext i8 %5 to i32` (char is signed on this target) and `icmp ne i8 %11, 0` | while.body, while.cond14 | accepted (row 504; D7) |
| `sub nsw i64 %sub.ptr.sub, 1` | if.end18 | accepted |

## What the safety triple will need (not proved here)
- **Two regions:** dst with at least dsize cells, and src. That is the first two-region precondition of the stepper rows; Green's
  `ldL`/`ldR`/`stR` already split a two-region frame.
- **The unbounded scan** `while (*src++)` is safe only when src holds a 0 inside its region. That is a CALLER precondition,
  ∃ k < R_src, f k = 0, and the scan's loop invariant is "no 0 in [0, o)".
- **C5's meaning:** C defines `p − q` only for two pointers into the same object. T may give it one meaning only: both operands
  from ONE region, the result the difference of their offsets. Any other `ptrtoint` use stays refused.

## Next (row 535, pre-approved)
Predictions first (PREDICTIONS-T-STRLCPY): C4 and C5 in T, red first on two fixtures of their own (probes/strlcpy/), byte-identical
on every program without them (row 531's diff and row 536's census), then a differential against native strlcpy. The safety
triple is the row after: a price note first.
