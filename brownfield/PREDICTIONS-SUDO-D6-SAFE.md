# STATUS-vir row 548: D6's safety triple for p2 (unescape_packed_fixed) — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`, after RESULTS-SUDO-D6-INTAKE (8c6517a).
**When this file is committed:**
- the generated term is committed beside it: Brownfield/TL_unesc_packed_fixed_mc.lean, from T at a41be8e,
  `--layer --no-default --movechk --name tl_unesc_packed_fixed_mc`, 33,145 B, 19 blocks;
- no proof of it exists, and no build has run on it.

## The claim (pinned here; the proof's source must state it, up to binder names)
`unesc_packed_safe (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
   (hk : BitVec.ofInt 64 k ≠ 0)
   (hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k) (SU.PostU fr ua Lf Lu ff)`

where `eUnescPacked ua size fr k = raiseT (tl_unesc_packed_fixed_mc ua size fr k)`, `SU.PostU` is stage 1's (from unchanged,
user_args holds something, whatever is returned), and

`Args fr Lf ff : Int → Nat → Prop`, `Args o 0 = True`,
`Args o (n + 1) = ∃ z : Int, o ≤ z ∧ z < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + z)) = 0 ∧ Args (z + 1) n`.

That is, from holds n zero bytes at increasing offsets from o: k NUL-terminated arguments, back to back, inside from's region.
The arguments may be empty, and bytes may follow the last one (V2's shape).

**Why each hypothesis:** without hsz, a store at t < D can fall outside user_args (stage 1's reason). Without hk, the loop body
never runs and for.end's `*--to` writes user_args[−1]: sudo's caller never passes k = 0 (NewArgc > 1), and D6 does not hide that.
Without hargs, the scan of the last argument reads past from's region.

## The predictions
| id | prediction |
|---|---|
| SD1 | **The claim closes on exactly hsz, hk and hargs**, with no fourth hypothesis. There is no sizing equation (size need not be Σ(len_i + 1)), no `size < 2^64`, no `k < 2^64`, no bound on Lf or Lu, and nothing about the bytes after the last argument. Axioms: `[propext, Classical.choice, Quot.sound]`. |
| SD2 | **0 library lines change** (Stepper, StepperV, Green, TLGreen, TLOps, Mop, l1/, l2/, GreenUnesc1, GreenStrlcpy2: `git diff` empty). **0 new op facts:** `bin add 64` (k−−, as `+ 0xFFFF_FFFF_FFFF_FFFF`) and `cmp eq 64` step by `mopR rfl rfl` inside `vrunV`, like stage 1's `bin sub 64` and `cmp ult 64`. **At most TWO new helper lemmas:** the decrement (kv ≠ 0 → (kv + allOnes).toNat = kv.toNat − 1) and Args' monotonicity in o. Stage 1's `room_lt`, `bv` and `PostU`, and strlcpy's NoZ lemmas, are reused, not copied. |
| SD3 | **The structure.** The INNER loop is block 3, by strong induction on (z − o).toNat, where z is the current argument's zero from Args. Its exit (block 3 false) reaches block 13 with o that argument's least zero. Block 10 (if.end) takes the next inner trip as its premise and has six arrivals, as stage 1's block 8. The OUTER loop is block 1, by induction on kv.toNat. Its invariant is 0 ≤ t ≤ D, 0 ≤ o, Args o kv.toNat, and ONE conjunct more than stage 1 carries: kv.toNat = 0 → 1 ≤ t, used only at block 17. Path 13 → 15 → 16 → 1 closes the outer trip at (t + 1, z + 1, kv − 1). **The tests whose Boolean is USED are exactly five:** block 1 (kv = 0), block 3 (`*from`), block 5 (`from[1] != 0`), and blocks 10 and 13 (the room checks). Blocks 4, 6, 7 and 8 take `ite_cases` with the Boolean discarded, as in stage 1, so **`ite_cases` appears 9 times**. Exactly ONE `by_cases`, at block 17 on t = 1 (whether `*--to` probes). Block 16's `o + 1 = 0` and block 15's `t + 1 = 0` are decided by context inside `vrunV`. |
| SD4 | **Size: ≤ 400 lines and ≤ 10 builds** (proof builds plus reds), point estimate 300 lines and 6 builds (3 proof, 3 reds). SURVEY-SUDO-D6 gave 250–400 lines for safety. Every build is at P2, on committed sources, in the existing built tree (the 02:25 brake allows it). |
| SD5 | **Three one-line reds, each committed with its predicted stopping step after the green proof and before its run.** R6: hsz cleared before block 12, so it stops at block 12's copy, the first store whose bound needs D ≤ Lu (stage 1's R1, transplanted). R7: the outer conjunct `kv.toNat = 0 → 1 ≤ t` not carried, so it stops at block 17's store at t − 1 (the k = 0 write at user_args[−1]). R8: the inner loop's zero witness not used for o < Lf, so it stops at block 3's load of `*from` (stage 1's R3, transplanted). |
| SD6 | **Custody:** T at a41be8e (`git show a41be8e:brownfield/tools/llvm2s1.py`) regenerates TL_unesc_packed_fixed_mc.lean byte for byte. |

**What would show this file wrong:** a hypothesis added to the claim; a library line changed; more than 400 lines or 10 builds; a
red that stops anywhere other than its pinned step. Each FALSE row is scored as written, never re-worded after the build.
