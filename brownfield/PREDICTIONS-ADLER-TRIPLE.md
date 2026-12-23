# STATUS-vir row 530: zlib adler32_z's memory-safety triple at L2, on the block stepper — predictions, pinned BEFORE any proof

Written 2026-12-01 ~03:5x PST by the 116th vir head on local branch `brownfield-layer`. Row 532 (RESULTS-STEPPER) built the
stepper and re-proved sum_copy with it, and re-priced this row at 200-350 lines plus 30-60 lines of new vstep rules. **When this
file is committed, neither T's adler32_z term nor any proof file below is in the tree.** The writer is also the builder.

## Measured before this file (T at the local head, `--layer --no-default`, output in scratch only)
- ACCEPTED, 31 blocks. Layout [adler, len, retval, adler.addr, len.addr, sum2, n, buf.addr, buf]. The moving pointer slot is
  buf.addr (state index 8, an `int` offset), and buf's capability is index 9. Assumed non-null: `%14 at if.end11:45` (C2).
- Layer ops: 175 = 83 `bin` + 37 `ofInt` + 35 `zext` + 11 `cmp` + **9 `chk`**. There are 35 loads, and no store, alloc or free.
- **The 9 `chk` ops all take a CONSTANT second operand:** `shl` by 16 (×3), `lshr` by 16 (×1) and `urem` by 65521 (×5).
  By `Chk.ap` (l2/VIRL2/ModInt.lean:88-102) each answers `some` for EVERY first operand, since 16 < 64 and 65521 ≠ 0. So the risk
  RESULTS-STEPPER named (a checked op making safety value-dependent) does not arise in this term.
- IR blocks (adler32_z.O0.ll): the five loops are the `len < 16` loop (`while (len--)`), the NMAX outer loop (`while.cond30`),
  its inner `do` (16 loads per trip), the tail `while (len >= 16)` (16 loads per trip) and the tail `while (len--)`. `return`
  (the last block) is the `--no-default` chain's default, entered by `enter_default`.

## The objects
- `Brownfield/TL_adler.lean`: T's term, GENERATED (`--layer --no-default --lean … --name tl_adler`) and committed as an object,
  never edited.
- `Brownfield/Stepper.lean` gains, generically:
  - a layer op step (TLGreen's `mopR`, its value by `rfl`);
  - a one-region load (`ld1`, from Green's `ldR` with an empty left part);
  - `bv_omega` beside `omega` as a branch and bound closer.
- `Brownfield/GreenAdler.lean`: `adler_safe (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2^64)
  (hL : len ≤ L) : Triple (RegionAt b L f) (eAdler adler b len) (fun _ => RegionAt b L f)`, with `eAdler := raiseT (tl_adler …)`.
  The postcondition is "the region unchanged, any result". No fault is the Triple's own first half.
- `Brownfield/RefuteAdler.lean` (the RED, refuted at L2 as BF6 was): the same triple at len = L + 1 is FALSE, shown by one
  kernel-evaluated run through `s1_nostick`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| AD1 | TL_adler's chain fact `tl_adler_body = chain 0 (splitN 64 …).1 (splitN 64 …).2` closes by `rfl` at the default limits, with 30 tested blocks and `return` as the default. Its fix atom's closedness lemma closes by `Atom.subst_wfB … rfl`. | the bf log; a length `example` | an error, raised limits, or other counts | blind |
| AD2 | The three vstep additions close generically (Stepper names no program) and add at most 60 lines. Each new alternative gets a red arm that fails where its side condition is false. | `wc -l` before/after; the reds' logs | more than 60 lines, a program named, or a red that does not fail | blind |
| AD3 | **Safety is value-free:** `adler_safe` takes NO hypothesis on `adler` or on `f`, and each of the 9 `chk` ops is discharged by `rfl` on its constant. | the statement as printed; the proof's `chk` steps | a hypothesis on adler or f, or a `chk` step that needs a fact about a value | blind |
| AD4 | Each of the 5 loops closes by induction on its remaining trip count, under a LINEAR invariant over the offset o (an Int), the remaining length r (a `BitVec 64`, read by `toNat`) and, for the inner `do`, n. The invariants are `o + r = len` (the `len < 16` and tail-byte loops), `o + 16·n + r = len` (inner `do`), and `o + r = len` (outer and tail-16). **Each carries `0 ≤ o ≤ len`**, which is F1's bound (READ-531): the moving offset never leaves [0, len] at a block entry. | the loop lemmas' statements | an invariant that needs adler's or sum2's value, a non-linear invariant, or an offset not bounded by [0, len] at some entry | blind |
| AD5 | GreenAdler.lean is at most 400 lines, with 0 `ite_true_rule`/`ite_false_rule`. At most 2 `set_option` raises, and only on the two 16-load blocks' lemmas (inner `do` body, tail-16 body). | `wc -l`; `grep -c` | > 400 lines, a hand-walked branch, or a raise elsewhere | blind |
| AD6 | The red: `¬ Triple (RegionAt 0 15 (fun _ => 0)) (eAdler 1 0 16) (fun _ => RegionAt 0 15 (fun _ => 0))`, by BF6's route (`s1_nostick` plus one `decide` on a run that sticks at the 16th load). len = 16 takes the tail-16 path, and its last load (offset 15) is out of a 15-cell region. | the bf log | the theorem not closing, or the run sticking elsewhere | blind |
| AD7 | At most 20 builds for the row, at P2. Each build's own outputs are under 30 MB (`find .lake/build -newer`). df is read before and after each build and reported, but no longer used to judge a build (RESULTS-STEPPER ST7). | `saltbuild EXIT=` lines; find | more than 20 builds, or a build's own outputs over 30 MB | blind |

**What it tests:** whether the stepper carries a real, unmodified 31-block C function at the price RESULTS-STEPPER gave (200-350
lines plus 30-60 of new rules), with safety value-free, as PRICE-ADLER-TRIPLE claimed.

**What would show this file wrong:** a row edited after T's term is committed into the tree.
