# STATUS-vir row 540: strlcpy's VALUE as the postcondition — the price, before any proof

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, from the term and row 537's proof only (no code, no
build). The writer is also the builder.

## The claim to price
Let **L be src's string length** in the term's own byte reading: 0 ≤ L < Ls, `ofInt 8 (fs (s + L)) = 0`, and `NoZ s fs L` (no
zero before it). That is hnul strengthened to its least witness, which exists whenever hnul does. Let **n = min(dsize − 1, L)**.
From `RegionAt s Ls fs ∗ RegionAt d Ld fd`, every finishing run of `eStrlcpy d s dsize`:
- **returns L**, as `bv (BitVec.ofInt 64 L)`;
- **leaves src unchanged**;
- **leaves dst = cpy**, where:
  - **cpy = fd when dsize = 0.**
  - **Otherwise cpy is pointwise:** for d ≤ a < d + n, `(ofInt 8 (fs (s + (a − d)))).toNat` (the term's own stored byte, by
    `toIntU 8`); at a = d + n, 0; elsewhere, fd a.

  This is OpenBSD's contract: copy at most dsize − 1 bytes, NUL-terminate when dsize ≠ 0, and return strlen(src).

The hypotheses are the safety claim's hds and hLs, with the least zero L in place of hnul. No cell range is needed.

## What changes from row 537 (read from GreenStrlcpy1/2 and the term)
- **dst's contents stop being ∀.** The copy loop's invariant gains `g = cpyAt o` (the first o cells copied, fd beyond). Each trip's
  store is `Function.update g (d + o) w`, with w = `(ofInt 8 (fs (s + o))).toNat`, and that equals `cpyAt (o + 1)` by `funext` and
  one case split on a.
- **At8 gains what block 8 needs for the value.** The copied-zero exit has o = L + 1 (its byte was zero, and NoZ held to o), and
  g = cpyAt (L + 1). That is already cpy, since n = L and the copied zero stores 0. The count's exit has o = dsize − 1 and
  g = cpyAt o, and the NUL store at d + o completes cpy (n = dsize − 1).
- **The scan returns L.** It stops at the first zero at or after o, which is L by NoZ and hz, so o_src = L + 1 at block 15. The
  return `ofInt 64 (L + 1) − 1` equals `ofInt 64 L` under L + 1 ≤ Ls < 2^63 (one BitVec lemma).
- **PostV** is `fun r σ => r = bv (ofInt 64 L) ∧ (RegionAt s Ls fs ∗ RegionAt d Ld (cpy …)) σ`. It is reached at `ret` from
  `g = cpy` by `funext`.

## Price
- **About 300–450 lines in two files** (row 537 was 292). Both stages are restated with the value facts. Add a spec of about
  30 lines: nCopy, cpyAt and cpy, with the update lemma. Add the BitVec return lemma.
- **6–12 builds at P2.**
- **No new stepper rule.** Every op is stepped already (row 537), so the work is in the invariants.
- **Risks:**
  - (a) the update/funext step per trip, with omega on the address cases;
  - (b) the copied-zero exit, where o = L + 1 must come from the byte test and NoZ, not from the loop count;
  - (c) heartbeats, with a function-valued invariant in each trip. Paid by one trip per declaration, as before.

## The stages (each with predictions first and a RESULTS file)
1. **V1: the chain and the copy loop with `g = cpyAt o`.** Block 8's value triple is a premise, with At8V carrying g and the exit
   kind.
2. **V2: blocks 8–15 with the NUL store, the scan's L and the return; then the claim `strlcpy_value`.**
3. **Reds:**
   - a mutant cpy with n = min(dsize, L) fails at the NUL store's equality;
   - a return claimed as L + 1 fails at block 15's `ret`;
   - L without NoZ (a zero, but not the first) fails at the scan's exit.

## Default (taken unless a word comes; reversible)
V1's predictions first, then V1's proof, then V2 likewise. The safety files are not edited. The value proof is its own pair of files,
as adler's value was.

**What would show this note wrong:**
- a stepper rule that has to be ADDED;
- a hypothesis beyond hds, hLs and the least zero L;
- more than 450 lines;
- more than 12 builds.
