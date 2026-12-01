# STATUS-vir row 546: the fixed unescape loop's VALUE as the postcondition — the price, before any proof

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`, from the term (TL_unesc_fixed_mc.lean), stage 1's
proof (GreenUnesc1.lean, `unesc_fixed_safe`) and the C (object-SUDO/unescape_one_fixed.c) only: no code, no build. The writer is
also the builder.

## The claim to price
Let **L be from's string length** in the term's own byte reading: 0 ≤ L < Lf, `ofInt 8 (ff (fr + L)) = 0`, and `NoZ fr ff L`
(no zero before it). That is hnul strengthened to its least witness, as strlcpy's value took it. Let:
- **bs** be from's bytes before L, each as the term reads it: `(ofInt 8 (ff (fr + j))).toNat` for 0 ≤ j < L;
- **unesc bs** be sudo's unescape, written as a list function (structural, two-step):
  - `unesc [] = []` and `unesc [b] = [b]`;
  - `unesc (b :: c :: r) = c :: unesc r` when b = 92 (`\`) and c is not a space in D4's C-locale reading (32, or 9–13);
  - otherwise `b :: unesc (c :: r)`.

  c is never 0 here: bs stops before from's first zero, which is the C's `from[1] != '\0'`;
- **U = (unesc bs).length** and **D = (ofInt 64 size).toNat** (size as size_t).

From `RegionAt fr Lf ff ∗ RegionAt ua Lu fu`, every finishing run of `eUnescFixed ua size fr` **leaves from unchanged** and
ends in exactly one of two cases:
- **U < D:** returns `pair (bool true) 0` (user_args itself), and **user_args = put (unesc bs ++ [0]) fu**. That is the unescaped
  bytes, then a NUL, then fu beyond.
- **D ≤ U:** returns `pair (bool false) 0` (NULL), and **user_args = put (take D (unesc bs)) fu**. That is the D bytes written
  before the room check failed, then fu.

`put l f` writes l from user_args's base (ua + i ↦ l[i]) and is f elsewhere. The hypotheses are stage 1's hsz (D ≤ Lu) and the
least zero L. There is no sizing equation and no cell range.

## What changes from stage 1 (read from GreenUnesc1 and the term)
- **user_args's contents stop being ∀.** Every `TU … g` premise in stage 1 quantifies g. The value pins it at the loop head (block
  1, at (t, o)) as **∃ P, g = put P fu ∧ P.length = t ∧ P ++ unesc (bsFrom o) = unesc bs**. Here `bsFrom o` is bs from index o
  (fuelled by L − o). That is the output so far, and what remains to be produced.
- **This is the step strlcpy did not have: the copy COMPRESSES.** The output index t is not the input index o. Each trip takes one
  of two shapes:
  - **(i)** the plain copy: o → o + 1, P → P ++ [b];
  - **(ii)** the escape: from++ at block 7's arm, then the copy, o → o + 2, P → P ++ [c].

  Each closes by one `unesc` unfolding lemma, chosen by the term's own tests. The tests' Booleans are already named in stage 1's
  blocks 2–7: `from[0] == '\\'`, `from[1] != 0` and the isspace pieces.
- **The two NULL exits gain their value.**
  - Block 8's room check fails at t = D with output remaining, so P = take D (unesc bs), because P is a prefix of length D.
  - Block 11's check fails at t = U = D after the loop.
  - Both reach block 14's `ret` with the flag set, already stepped in stage 1 (u9, u12).
- **The success tail (block 13):** the trailing ' ' at t = U, then the NUL over it (its probe at t − 1 when t ≠ 0, as stage 1
  stepped it). That gives put (unesc bs ++ [0]) fu by one update lemma, and retval := user_args gives r = 0.
- **PostV** is a disjunction on the returned flag, reached at block 14 from (fl, r, g) by `funext`.

## Price
- **About 380–600 lines in two files.** Stage 1 was 220 lines; strlcpy's value was 276 over a 292-line safety proof.
  - The spec is about 60 lines: unesc and its two unfolding lemmas, bsFrom with its unfolding under NoZ, put and its update lemma,
    and the prefix lemma for take D.
  - The compression invariant is new: strlcpy's cpyAt was pointwise, and here dst is a LIST function of from.
- **8–14 builds at P2.**
- **No new stepper rule.** Every op is stepped already (stage 1), so the work is in the invariants and the spec.
- **Risks:**
  - (a) the escape trip's two loads (o and o + 1) must give `bsFrom o = 92 :: c :: bsFrom (o + 2)`. That needs o + 1 < L, from
    the `from[1] != 0` test and NoZ, not from the loop count;
  - (b) isspace's five tests must assemble into one `isSp c` Boolean, where stage 1 discarded four of them (`ite_cases` both
    arms);
  - (c) heartbeats, with a list-valued invariant in each trip. Paid by one trip per declaration, as before.

## The stages (each with predictions first and a RESULTS file)
1. **V1: the spec, and the loop (blocks 1–10) with the P invariant.** Block 11's value triple is a premise.
2. **V2: blocks 11–14 (the two NULL exits, the tail and the return), the entry, and the claim `unesc_fixed_value`.**
3. **Reds:**
   - a spec that keeps every backslash (no drop) fails at the escape arm's trip;
   - NULL claimed at D ≤ U + 1 fails at block 11's room check;
   - the success value without the trailing NUL (put (unesc bs) fu) fails at block 13's NUL store.

## The claim checked against T's interpreter, before any proof (tools/sudo_value_check.py → logs/sudo-value-check.out)
- The population is every from of 1–4 bytes over {a, `\`, space, 9, 13, 14, NUL} that holds a zero. Bytes after the first zero
  are included, as in W2. It runs every Lu in 1–5 and every size D in 0–Lu (hsz). user_args starts as 200 + j, so fu shows.
- That is **24,920 runs** (1,246 froms × 20 (Lu, D) pairs). **All 24,920 match the claim** on the flag, user_args and from;
  0 mismatch.
- **Positive controls** are two planted spec mutants, run over the same population:
  - "keep every backslash": **686** mismatches;
  - "NULL at D ≤ U + 1": **4,721** mismatches.

  So the check is not blind to either.
- **Limits:**
  - T's interpreter is not the kernel, and this is not a proof.
  - The alphabet holds no byte ≥ 128, so the `ofInt 8` reading of a cell outside 0–255 is not exercised.
  - Lu ≤ 5 and |from| ≤ 4.

## Default (taken unless a word comes; reversible)
V1's predictions first, then V1's proof, then V2 likewise. The safety file (GreenUnesc1) is not edited. The value proof is its own
pair of files, as strlcpy's and adler's values were.

**What would show this note wrong:**
- a stepper rule that has to be ADDED;
- a hypothesis beyond hsz and the least zero L;
- more than 600 lines;
- more than 14 builds;
- a run whose value the claim above does not describe (the native ASan matrix's W0–W3, read as values, is a check available
  before any proof).
