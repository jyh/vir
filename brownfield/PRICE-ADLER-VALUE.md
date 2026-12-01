# STATUS-vir row 534: adler32_z's VALUE (the Adler-32 checksum) as the postcondition — the price, before any proof

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`, from the term and row 530's proof only (no build). The
writer is also the builder.

## The claim to price
With a0 = adler & 0xffff, b0 = (adler >> 16) & 0xffff and d_i = buf[i] mod 256, the result is `(B mod 65521) << 16 | (A mod 65521)`,
where A = a0 + Σ_{i<len} d_i and B = b0 + Σ_{j<len} (a0 + Σ_{i≤j} d_i). This is zlib's own definition, and it holds for every 64-bit
`adler` input: the C code masks it, so a0 may be up to 65535 and is reduced only modulo 65521.

## What changes from row 530 (read from GreenAdler.lean and the term)
- **The values stop being ∀.** Each loop lemma gains two value facts: the adler slot and the sum2 slot are congruent to A and B over
  the prefix read so far, modulo 65521, and each is BOUNDED so that no 64-bit add wraps. With uLong 64-bit, the NMAX bound is far
  from 2^64; it is a 32-bit bound kept by the source. The bounds are linear. The sums are an opaque atom with a successor lemma,
  as `sumTo_succ` was for sum_copy.
- **The three VALUE branches stay split (`ite_both`)**, but each arm now proves that both arms give the same residue. That is
  one omega fact each.
- **The 16-load blocks** each add 16 sum steps per trip. A block-level lemma (DO16 as one function of 16 bytes) may be needed if
  omega's problem size grows past the default limits. That is the open risk.
- **New pieces:** a spec file (~60 lines: A, B and the final packing as Nat functions, plus their successor lemmas); BitVec→Nat
  no-wrap facts for add, and for urem/shl/or at the end (~60 lines, generic); the five loop lemmas re-stated with the value
  facts.

## Price
- About **550-800 lines**: row 530's 276 lines grow about 2×, plus the spec and no-wrap lemmas. **10-25 builds** at P2.
- The stepper needs no new rule. vstep already steps every layer op by `mopR rfl rfl`. The work is in the invariants and in
  omega.
- Against a hand method this is not comparable. Row 530 measured that the stepper removes dispatch, and the value adds
  arithmetic, which no stepper removes.

## Default (taken unless a word comes; reversible)
Stage it, predictions first, red first:
1. the spec file and the len == 1 path (one byte, both MOD branches);
2. the `len < 16` loop;
3. NMAX's two loops, where the DO16 risk is measured;
4. the tail loops and the whole claim;
5. a red: the result's value refuted by one concrete run at a wrong spec (for example, without the final MOD).
Row 535 (the survey's second function) is NOT blocked by this: it can run first if the campaign wants breadth over depth.

**What would show this note wrong:** a loop whose value invariant is not linear modulo 65521 (then omega cannot carry it), or a
16-load block that no default-limit build closes even with a DO16 lemma.

## Addendum 1 (the same head, the same hour, before any proof): the claim needs a VALID input
Read from blocks 1-5, the `len == 1` path. It subtracts 65521 from adler at most once, and from sum2 at most once. With a0 ≤ 65535
and b0 ≤ 65535 (an arbitrary masked input), b0 + a1 can reach 65535 + 65520 = 131,055. One subtraction then leaves 65,534 ≥ 65521,
and the result is NOT `B mod 65521`. So the claim above is FALSE for arbitrary 64-bit `adler`. It must assume what zlib's interface
documents: `adler` is a valid Adler-32 value (a0 < 65521 and b0 < 65521, and nothing above bit 31), as returned by a previous call
or the initial 1. That precondition joins the claim. Stage 5's red becomes this case: a concrete run at a0 = 65520, b0 = 65535,
len = 1, buf[0] = 0. The code's sum2 ends at 65,534, and the unconditional spec's B mod 65521 is 13.
[CORRECTED the same hour, before any quote: this line first named a0 = b0 = 65535, where the code and the spec AGREE (14 and 28).
Both cases were checked by a script.]
