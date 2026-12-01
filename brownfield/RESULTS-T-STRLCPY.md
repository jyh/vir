# STATUS-vir row 535: T learns strlcpy's two constructs (C4 copy slots, C5 pointer difference) — scored (PREDICTIONS-T-STRLCPY SL1–SL6)

Scored 2026-12-01 by the 118th vir head on local branch `brownfield-layer`. The intake census is SURVEY-STRLCPY (fca618f). The
predictions (6873975) precede every fixture, tool and T change of this row. The writer is also the builder. **A non-author read is
OWED.** No Lean. Nothing is pushed.

## The result
- **OpenBSD strlcpy (openbsd/src bf198cc6, blob 7e3b9aef) is now ACCEPTED by T** in the four layer modes (T at db8968c). Its term
  agrees with native strlcpy on **400/400 inputs**: the return value and every dst cell, with and without `--movechk`.
- **C4:** a pointer slot may hold a COPY of another slot's pointer (`osrc = src`). It is a moving slot whose region is the
  source's, and a copy is never probed.
- **C5:** `p − q` is the difference of two offsets, for two pointers into ONE region of i8 cells. Three cases are refused:
  - across two regions, where C leaves it undefined;
  - on wider cells, where clang's `sdiv exact` would divide an element difference again;
  - any other use of a `ptrtoint` value.

## Scores
| id | measured | verdict |
|---|---|---|
| SL1 | `tools/check_t_strlcpy.py` on T at f66750d: **all four fixtures REJECTED in all 8 modes, 32 DIFFER, rc 1.** *(Pre-Add. 1 figure. With c5_mid added, the tool at e0d50f1 reads 5 fixtures and 40 REJECTED: Add. 2, READ-535 N2.)* c4_copy (`ptr slot q holds 3, …`), c5_diff and c5_wide (`ptr slot q holds 0, …`) fail at C4's message `… which is not a region base`. c5_cross fails at `outside the first subset: %sub.ptr.lhs.cast = ptrtoint …`. (The tool at 442cbc8 crashed on its own int-keyed dict before any measurement; fixed at b8ea8b8, then run.) | **HOLDS** |
| SL2 | The same tool on T at db8968c: **0 DIFFER, rc 0**, 80 outcomes. c4_copy gives 2·cell[n] at n ∈ {0, 3, 15}, and c5_diff gives min(n, 5) at n ∈ {0, 3, 5, 9, 16}, in all 8 modes. c5_cross is refused for "two regions" and c5_wide for "i32", in all 8 modes. | **HOLDS** |
| SL3 | strlcpy: **ACCEPTED in the 4 layer modes**, with ptr_slots `{dst.addr: dst, src.addr: src, osrc: src}` and osrc, src.addr and dst.addr in the layout as offsets. **REFUSED in the 4 default modes** at `add without nsw/nuw … %dec = add i64 %3, -1`, the countdown. | **HOLDS** |
| SL4 | `diff_t_versions.py` (f66750d's T against db8968c's, probes/strlcpy excluded): **28 files × 8 modes = 224 runs (140 accepted by the old T); 0 differ.** `check_t_movechk.py --census`: **38 files × 8 modes = 304 runs (192 accepted, 56 with a moving slot); 56 differ; 0 mismatches.** *(Pre-Add. 1 figures. At e0d50f1 the census reads 39/312/200/64: Add. 2, READ-535 N2.)* | **HOLDS** |
| SL5 | `tools/diff/run_diff_strlcpy.py` (seed 20261201): **400/400 agree** (300 of 300 truncating inputs, dsize ≤ slen). With `--movechk`: **400/400**, every scan ending one past its region's last cell. **MUTANT** (C5 reads the left offset only, one-line sed `d = ('prim', 'sub', [a_[2], b_[2]])` → `d = a_[2]`): **also 400/400.** osrc is copied at offset 0, so `o_src − 0` = `o_src`: strlcpy never exercises C5's right operand, and neither does c5_diff. | **400/400 HOLDS; the mutant clause FALSE** (a prediction error: the object cannot discriminate it; Add. 1 adds the arm that can) |
| SL6 | `git diff --stat f66750d db8968c -- tools/llvm2s1.py`: 56 insertions, 2 deletions. 20 of the insertions are the selftest arm A19, so **36 lines** of T outside it (≤ 40). The selftest reads `0 arms failed`. | **HOLDS** |

## Addendum 1 (the same head): the arm SL5's mutant lacked
- **`probes/strlcpy/c5_mid`:** `p += k; q = p; step p while n > 0 && *p; return p − q;`. It copies q at offset k, so C5's RIGHT
  operand is k. It was added to check_t_strlcpy.py (69d7667) with C's value computed by the tool.
- **On T at db8968c:** 32 of 32 runs AGREE (k, n ∈ {(0, 3), (2, 9), (6, 4), (7, 0)}, 8 modes).
- **On the SL5 mutant:** **24 DIFFER**, exactly the three inputs with k ≠ 0 × 8 modes, with the mutant returning p's offset
  (5, 10, 7 against C's 3, 4, 0). k = 0 agrees, as it must.
- C5's right operand is now exercised and its mutant is red. This is the idiom law's clause 5: a shape the suite had never
  once produced.

## Addendum 2 (2026-12-01, the 119th vir head): evidence's non-author read (READ-535, bus @118,535,513)
- **Verdict: CONCUR** on row 535 at e0d50f1. No MED, no LOW. Read cold from git objects; no Lean built by the reader. SL1–SL6 and
  Add. 1 re-drive as scored.
- The three asks, each **YES** at the object:
  - (1) C5: every integer consumer funnels through `val()`. Of 26 shapes in all 8 modes, 7 are accepted with C's value and 19
    are refused (uintptr returned, stored, masked or compared; p < q; to i32; sub nsw; i32 cells; two params; inttoptr).
  - (2) C4: a copy chain resolves; two regions on branches, a cycle and an uninitialised copy are each refused. A copy given the
    OTHER region is still refused by the store-time region check; only with that check also off does a wrong value appear.
  - (3) The differential compares the return and every dst cell: a native-side flip reads 0/400, and a flip at dst[dsize] reads
    135/400 (400 − 265, derived from the generator). T's term also leaves every src cell and heap key unchanged on 400/400.
- The object: upstream blob 7e3b9aef, hash-checked; the diff is exactly CMD.txt's declared changes.
- **NOTES taken:**
  - N1: C5's i8 test reads the region's type in translation order, so `q = p; return p − q;` with no earlier access is refused.
    That is the safe direction, kept as a limit.
  - N2: SL1's 32 and SL4's census figures above are pre-Add. 1. At e0d50f1, SL1 reads 40 REJECTED (5 fixtures) and the census
    reads 39/312/200/64. Both rows now carry both figures.
  - N3: strlcpy's term grows 14,060 → 21,552 B under `--movechk` at e0d50f1 (`--name tl_strlcpy`). Re-driven by me: the same
    command at 3359825 reads 14,060 → 21,546 B. Row 538 dropped `osrc` from the header label, which is the 6 B. Under
    `--name tl_strlcpy_mc` (four occurrences of `_mc`) each term is 12 B longer: 14,072 → 21,558 B, the figures in
    RESULTS-T-MOVECHK Add. 1.
  - N4: row 538 already fixed the label naming the copy-only `osrc`.

## What this does NOT claim
- That strlcpy is SAFE. That is the next row's triple: two regions (dst with at least dsize cells, src), and a caller
  precondition that src holds a 0 inside its region (the unbounded scan). A price note comes first.
- That T is correct. T stays untrusted; the differential agrees on 400 inputs.
- A census gap, stated: MC4's census counts a slot as moving when it has an `off` component, but `--movechk` probes only
  self-moves. A program whose ONLY moving slots are copies would have an `off` slot and no probe, so it would read as a census
  MISMATCH. None exists in the population (0 mismatches); the census's rule would need "a self-moving slot" if one appears.

**What would show this file wrong:** a figure that does not re-drive from the committed tools at the shas named, or a mutant that
is not the one-line sed named.
