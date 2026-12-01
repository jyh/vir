# STATUS-vir row 543 stage 1: the FIX's safety triple (unescape_one_fixed) — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`, after PRICE-SUDO-TRIPLE (d7a2af3).
**When this file is committed:**
- the generated term is committed beside it: Brownfield/TL_unesc_fixed_mc.lean, from T at a41be8e,
  `--layer --no-default --movechk --name tl_unesc_fixed_mc`, 23,684 B;
- no proof of it exists, and no build has run on it.

## The claim (pinned here; the proof's source must state it, up to binder names)
`unesc_fixed_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
   (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostU fr ua Lf Lu ff)`

where `PostU fr ua Lf Lu ff = fun _ => RegionAt fr Lf ff ∗ (fun σ => ∃ g, RegionAt ua Lu g σ)` and
`eUnescFixed ua size fr = raiseT (tl_unesc_fixed_mc ua size fr)`.

## The predictions
| id | prediction |
|---|---|
| SU1 | **The claim closes on exactly hsz and hnul**, with no third hypothesis. In particular there is no sizing equation, no `size < 2^64`, and no bound on Lf or Lu. Its axioms are `[propext, Classical.choice, Quot.sound]`. |
| SU2 | **No stepper rule is added, and no library file changes** (Stepper, StepperV, Green, TLOps, Mop, l1/, l2/: 0 lines). `bin sub 64`, `cmp ult 64`, `zext 8→32` and `ofInt 64` step by `mopR rfl rfl`, so **0 new op facts**. At most THREE new BitVec/Int helper lemmas. The room check's `(ofInt 64 size − ofInt 64 t) <ᵤ 1 = false` with 0 ≤ t ≤ D gives t < D, where D = (ofInt 64 size).toNat. |
| SU3 | **The structure.** Block 8 (if.end) has a PREMISE-shaped lemma, At_ie: 0 ≤ o, no zero in from[0, o], 0 ≤ t ≤ D. All six paths from block 2 reach it. The loop at block 1 runs by strong induction on (k0 − o).toNat, k0 being hnul's witness. **Exactly four tests use `ite_cases`:** block 1 (`*from`), block 3 (`from[1] != 0`), block 8 and block 11 (the two room checks). Every other branch either is decided by the context or takes both arms. Block 13's `*--to` probe needs a case split on t = 0 before stepping. |
| SU4 | **Size: ≤ 420 lines and ≤ 13 builds** (the price's stage-1 bound), point estimate about 280 lines and 8 builds. Every build is at P2, on committed sources. |
| SU5 | **Three one-line reds, each committed with its predicted stopping step after the green proof and before its run** (as row 537's SB5). R1: hsz removed, so it stops at the first user_args access whose bound needs it, block 10's to-probe load. R2: the `from[1] != 0` Boolean unused, so it stops at At_ie's discharge on a skip path. That is m1's bug, seen in the proof. R3: hnul removed, so it stops at block 1's load of `*from`. |
| SU6 | **Custody:** T at a41be8e regenerates TL_unesc_fixed_mc.lean byte for byte. |

**What would show this file wrong:** a hypothesis added to the claim; a library line changed; more than 420 lines or 13 builds; a red
that stops anywhere other than its pinned step.
