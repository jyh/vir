# STATUS-vir row 536: T checks a moving pointer slot when it is STORED — the price and design, before any code

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, for evidence READ-530 F1's home (a), as queued in
STATUS-vir row 536. No code and no build. The writer will also be the builder.

## The gap (READ-530 F1, RESULTS-T-ADLER F1)
- Since row 531 (C1), T accepts a moving pointer slot: `buf++` and `buf += 16` store a gep of the slot's own pointer back into it.
- A load then goes through (cap, offset + k). L2 faults only at a LOAD whose index is outside [0, R(cap)).
- So a pointer formed outside [0, R] that is never loaded is not caught: `p += 20; p -= 19; return *p` on 16 cells reads cell 1,
  where the C is UB.
- adler32_z is not affected, because its proofs discharge 0 ≤ o ≤ len at every loop head. But no Triple STATES it.

## What L2 can express
L2's memory ops are alloc, load, store and free (Sig2.lean:22). There is no size query, so the check must be built from them.
**A probe load:** when a moving slot is stored with the new offset o', T emits
`ite (o' = 0) <continue> (letOp load [cap, o' − 1] (<continue>))`, and the loaded value is discarded.
- If o' = 0, nothing is needed: 0 is in [0, R].
- If o' ≠ 0, the probe faults exactly when o' − 1 ∉ [0, R), that is when o' < 0 or o' > R. That is C's rule: in [base, base + R],
  one-past-the-end included.
- So the SAME Triple that discharges every load now discharges every stored pointer. No new L2 op and no new axiom are needed.
- **Limit, stated:** only STORED moves are checked. T's C1 accepts a gep only when it is stored back into its own slot, and a gep
  that is never stored is refused today. If C1 widens, this check must widen with it.

## What it costs
- **T (tools/llvm2s1.py:601-606):** about 15 lines at the moving store, plus a `--movechk` flag OR a default. Programs without a
  moving slot must translate BYTE-IDENTICAL (sum_copy, the plants, u32_add, land).
- **T's selftest:** a new arm, red on today's T. The fixture is the `p += 20; p -= 19` shape on 16 cells: accepted and reading
  cell 1 today, a fault on the probe after.
- **adler32_z's term changes** at its four moving stores: blocks 11 (`buf++`), 18 (`buf += 16`), 24 (`buf += 16`) and 27
  (`buf++`). TL_adler.lean is regenerated and the differential re-run (403/403 expected).
- **The proofs re-close on the new term.** At each probe the stepper meets an `ite` that vomega decides (o' = j + 1 or j + 16 > 0)
  and a load whose bound omega already has (o' − 1 < len ≤ L, from the loop invariants).
  - Expected: no new lemma, no change to any statement.
  - The chain facts (`ad_chain`, `ad_default`, `eAdler_eq`) re-check by rfl.
  - The files re-built are GreenAdler, V1–V4, AdlerS1, RefuteAdler and RefuteAdlerV.
  - **About 5–15 builds at P2.**
- **What changes in the claims:** none of their statements. Their meaning grows: `adler_safe` now also says that every stored
  pointer stays in [0, len], the bound READ-530 F1 asked to have stated.

## Default (taken unless a word comes; reversible)
1. Predictions first, written against T and the new term before either changes.
2. T's selftest arm, red first.
3. The T change under a flag (`--movechk`), so the old term stays reproducible for rows 530–534's logs.
4. adler's term regenerated with the flag as a NEW object (TL_adler_mc.lean beside TL_adler.lean), never an edit of the old one.
5. The proofs ported to it, in new files, with `adler_safe_mc` and `adler_value_mc` stated as the old ones.

**What would show this note wrong:**
- a probe that faults at o' = R (one past the end);
- a program without a moving slot whose output changes;
- an adler proof that needs a new lemma or a changed statement on the new term.
