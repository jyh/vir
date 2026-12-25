# STATUS-vir row 543 stage 2: m2 under the caller's sizing — results against PREDICTIONS-SUDO-TRIPLE-2 (4c3820a)

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`. The order of commits:
- predictions with the generated term (4c3820a);
- the first cut (29b60db), with mRet and the entry spliced from the generated term by a script, not typed;
- bf-153 GREEN, with the two reds pinned to their lines (943ad4e);
- then bf-154 and bf-155, starting 6 and 10 s after 943ad4e.

## The result
`Brownfield.SM.unesc_m2_safe` is **GREEN at the FIRST build** (bf-153, `saltbuild EXIT=0`, 0 errors in both orders, on
`[propext, Classical.choice, Quot.sound]`):

`unesc_m2_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int)) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr) (SU.PostU fr ua Lf Lu ff)`

**m2, the fix with BOTH room checks removed, is memory-safe under the caller's sizing alone.** from has a zero byte at some k with
k + 1 ≤ Lu: its least zero L has L + 1 ≤ Lu, which sudo's sizing loop gives. There is no hypothesis on size, which m2 never reads.

**With stage 1, this is SI6's term half.** `from[1] != '\0'` keeps every read in from, and the caller's sizing keeps every write in
user_args. The maintainers' room checks are not needed for the CVE when the buffer is sized from the same string. They are what
keeps the fix safe when it is not (stage 1 needs no sizing equation; stage 3 refutes m2 on W3).

## Scores
| id | measured | verdict |
|---|---|---|
| SM1 | The claim closes on hzc alone (the statement above, from the source at 943ad4e, identical to the pinned one), on three axioms, for `w1` and `unesc_m2_safe`. | **HOLDS** |
| SM2 | 0 library lines (`git diff 4c3820a 943ad4e` over Stepper, StepperV, Green, TLGreen, TLOps, Mop, l1/, l2/ and GreenUnesc1 is empty), 0 op facts, 0 new helper lemmas. The file reuses stage 1's `PostU` and `bv`, and strlcpy's NoZ lemmas. | **HOLDS** |
| SM3 | The block-1 invariant is stage 1's plus t ≤ o. Block 8 (w8, the copy) is the join, with the next trip as its premise; it has six arrivals (`H8o` four times, `H7` twice). **The tests whose Boolean is used are exactly blocks 1 and 3.** Blocks 2, 4, 5 and 6 use `ite_cases` with the Boolean discarded, as in stage 1. Block 9 splits on t = 0. | **HOLDS** |
| SM4 | **160 lines ≤ 200. 3 builds ≤ 6** (bf-153 green at its first build, plus the two reds), each `ticket P2`, on committed sources. | **HOLDS** |
| SM5 | **R4** (the sizing weakened to k0 ≤ Lu): **bf-154 RED, TWO errors**, :129 and :136, as pinned. At :129, `omega could not prove the goal`: block 1's exit into block 9 needs t < Lu, and t = k0 = Lu is now allowed. That is the trailing `' '` one past user_args, W3's shape. :136 is the statement change's own type mismatch at w0's call. **R5** (`clear hto`, t ≤ o not carried): **bf-155 RED, FIVE errors**, all `omega could not prove the goal`, at :102, :103, :115, :116 and :129, as pinned. These are both arrivals at block 8 (t < Lu), both next trips (t + 1 ≤ o + 1 and t + 1 ≤ o + 2), and block 9. So every write bound in m2 rests on t ≤ o. Each omega failure prints its counterexample, so these stops are displayed, not inferred. | **HOLDS** |
| SM6 | T at a41be8e regenerates TL_unesc_m2_mc.lean byte for byte (checked with the stage-1 custody run's T copy). | **HOLDS** |

## Stage 2, whole
- **One file, 160 lines, 3 builds.** The price was 150–300 lines and 4–9 builds. **All 6 predictions HOLD.**
- No slips of mine in this stage. Stage 1's lesson was applied: both generated terms were spliced by script, and every error count
  used both needle orders.

## What this does NOT claim
- That T is correct (the proof is about TL_unesc_m2_mc as printed), anything about the VALUE, or anything outside the narrowed loop.
- That m2 is a fix anyone shipped. It is the maintainers' fix with one of their two changes undone, built to measure which change
  does what.
- Overlapping buffers: the separating `∗` covers non-overlapping from and user_args only.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named, a red that is not its one-line
`diff`, or a statement that differs from the source at 943ad4e.
