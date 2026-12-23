# STATUS-vir row 543: the narrowed sudo object's triples — the price and design, before any code

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`, after row 542 (RESULTS-T-SUDO, d41029d). No code and
no build. The writer will also be the builder. The terms are T's at a41be8e under `--layer --no-default --movechk`, as strlcpy's
were; each is generated, never edited, with its predictions.

## The claims (drafts; each stage's predictions pin them)
- **Stage 1, the FIX is safe with no sizing equation:**
  `unescape_fixed_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
     (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
     (hnul : ∃ k : Int, 0 ≤ k ∧ k < Lf ∧ BitVec.ofInt 8 (ff (fr + k)) = 0) :
   Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostU fr ua Lf Lu ff)`
  - PostU: from unchanged, user_args holds something (any g), whatever the return. **No run faults.**
  - **Two hypotheses, and no others.** size is read as the term reads it, as size_t, so no size < 2^64 is needed. Nothing bounds
    Lf or Lu. to's offset t never exceeds D = (ofInt 64 size).toNat < 2^64, so `ofInt 64 t` is exact and `size − t` does not wrap.
  - **Why each one:** without hnul, the scan reads past from's region. Without hsz, a store at t < D can fall outside user_args.
    The room checks bound t by D, not by Lu.
- **Stage 2, m2 (the fix WITHOUT its room checks) is safe under the caller's sizing:** the same claim for m2's term, with hsz
  replaced by `hcall : L + 1 ≤ Lu`, where L is from's least zero (the four facts of strlcpy's value row). m2 never reads size.
  - **The invariant this needs:** t ≤ o ≤ L. Each trip writes one byte and consumes one or two, and `from[1] != '\0'` keeps
    o ≤ L. Then the trailing ' ' goes at t ≤ L < Lu.
- **Stage 3, the reds in the term**, by TLRefute's route (a kernel-evaluated run that sticks contradicts any triple through
  `s1_nostick`). Each witness is the native one:
  - p1 on W1 (`\` NUL, Lf = Lu = size = 2): stuck at the load from[2]. That refutes stage 1's statement for p1.
  - p1 on W2 (`\` NUL `AAAAA`, size = Lu = 2): stuck at user_args[2]. This is the write half.
  - m1 on W1: stuck at from[2]. That is the fix without `from[1] != '\0'`.
  - m2 on W3 (`a` NUL, size = Lu = 1): stuck at user_args[1]. That is stage 2's hcall dropped.
  - **Controls:** p2 on each of the four witnesses finishes. Stage 3's runs read the cells natively measured; TS7 already agrees
    with them in T's interpreter.

## The machinery, as it stands
- **Two regions, from LEFT (only loaded, `ldL`) and user_args RIGHT (only stored, `stR`).** This is strlcpy's frame with the
  roles named differently.
- **The layout** is [size, size.addr, to, from.addr, retval, user_args, from, retval's flag]. size is a `bits 64`. The three
  offsets are ints. The two caps come next, and the bool flag is last.
- **New in these terms, against strlcpy's:**
  - the room check: `ofInt 64 (t − 0)`, then `bin sub 64`, then `cmp ult 64`;
  - the nullable `ret`, an `ite` on the state's bool;
  - zext i8 → i32 and the signed compares of the isspace test.
  - **No new stepper rule is expected.** `bin` and `cmp .ult` are MOp operators already in adler's term (TL_adler_mc has one
    `cmp .ult`). TLOps' `zext8_32` holds only for cells 0..255, and here the cells are any Int (strlcpy's `ofInt 8` reading).
    So there are at most THREE new op facts, of the `subNsw64` kind: sub64, ult64, and zext8_32 in the general-cell form.
- **Path fan-out:** six paths from while.body reach if.end (the unescape test, then the isspace chain). Like strlcpy's block 8,
  if.end gets a premise (At_ie) that every path discharges, so the loop trip is if.end → while.cond → while.body → if.end.
  Only the two tests that the loop must KNOW use `ite_cases`: `from[0] == '\\'` and `from[1] != 0`. The isspace tests use
  `ite_both`.

## What it costs
- **Stage 1: 260–420 lines, 7–13 builds.** strlcpy's safety was 292 lines and 9 builds for 16 blocks. Here there are 15 blocks,
  one loop instead of two, and the room checks' unsigned arithmetic.
- **Stage 2: 150–300 lines, 4–9 builds.** It reuses stage 1's path lemmas where the blocks coincide, since the condition chain is
  the same source lines.
- **Stage 3: 80–200 lines, 3–7 builds.** Four refutations and their controls. adler's value red was one refutation in 81 lines.
- **The row: 490–920 lines, 14–29 builds, all at P2.**
- **Risks:**
  - (a) At_ie's six discharges, each a short `vrunV` through two to five condition blocks;
  - (b) the room check's `ult` as a fact about t < D, from BitVec subtraction;
  - (c) the nullable `ret`: both arms reach PostU, and NULL's arm also leaves user_args holding something;
  - (d) stage 3's kernel evaluation: W2's run is the longest, about 3 trips past the argument.

## Default (taken unless a word comes; reversible)
Stage 1 first: its predictions with the term generated (TL_unesc_fixed_mc), then the proof. Stage 2 and stage 3 follow in order,
each with its own predictions file.

**What would show this note wrong:** a stepper rule that has to be ADDED; a stage-1 hypothesis beyond hsz and hnul; stage 1 over
420 lines or 13 builds; any stage-3 run that does not stick where the native run faulted.
