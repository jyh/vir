# STATUS-vir row 709 step 2: the safety triple for p2's writer (cares_encode_fixed) — predictions, pinned BEFORE any proof

Written 2026-12-04 by the 164th vir head on local branch `brownfield-layer`, after row 709 step 1 (be68451: p2's own writer, its
`size_t len`; ERRATUM E1). Template: PREDICTIONS-SUDO-D6-SAFE (row 548) and its scored RESULTS (250 lines, 5 builds).
**When this file is committed:**
- the generated term is committed beside it: Brownfield/TL_cares_encode_fixed_mc.lean, from T at 736ada1 (the working T is
  byte-identical to `git show 736ada1:brownfield/tools/llvm2s1.py`), `--layer --no-default --movechk --name
  tl_cares_encode_fixed_mc`, 44,694 B, 33 blocks (block_map: 23 loads, 6 stores, 49 layer ops; the same jumps as
  cares_encode's term, `len` at width 64 where p1's is 32);
- no proof of it exists, and no build has run on it.

## The claim (pinned here; the proof's source must state it, up to binder names)
`cares_fixed_safe (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
   (hz0 : 0 ≤ z) (hzL : z < (Ln : Int))
   (hzero : BitVec.ofInt 8 (fn (name + z)) = 0)
   (hroom : z + 2 ≤ (Lq : Int)) :
 Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (eCaresFixed q0 name) (SU.PostU name q0 Ln Lq fn)`

where `eCaresFixed q0 name = raiseT (tl_cares_encode_fixed_mc q0 name)` and `SU.PostU` is sudo stage 1's (name unchanged, q0
holds something, whatever is returned). z is ANY zero of name inside its region, not necessarily the first: the writer stops at
the first zero z₀ ≤ z, and p2's room, strlen + 2 = z₀ + 2, is at most z + 2. So the claim at z = z₀ is p2's sizing exactly.

**Why each hypothesis:** without hzL/hzero the scans read past name's region; without hroom the stores (the length bytes, the
copies, the final zero) can fall outside q0. hz0 places z in the region.

## Predictions
| id | prediction |
|---|---|
| CS1 | **The claim closes on exactly hz0, hzL, hzero and hroom.** No bound on z beyond Ln, NO 2^31 bound (p2's counter is size_t; E1), nothing about the bytes after z, no "first zero" (NoZ) hypothesis, nothing about the 63-byte rule. Axioms `[propext, Classical.choice, Quot.sound]`. |
| CS2 | **0 library lines change** (Stepper, StepperV, Green, TLGreen, TLOps, Mop, GreenUnesc1, l1/, l2/: `git diff` empty). sudo stage 1's `PostU`, `bv` and `room_lt` are reused, not copied. **At most TWO new op facts**, both truncations (64 → 8 for `(unsigned char)len`, 64 → 32 for the return); `bin add 64`, `cmp ult 64`, `sext 8 → 32`, `ofInt 64` and `toIntU 8` step by `mopR rfl rfl` inside `vrunV`. |
| CS3 | **The structure: THREE loop lemmas, each by strong induction.** The OUTER loop at block 4 on (z − n).toNat, n = name.addr's offset, with the invariant 0 ≤ t ≤ n ≤ z (t = q's offset): each label writes its length byte and at most as many bytes as it consumes, and consumes its dot. The COUNT loop at block 8 on (z − p).toNat, with n ≤ p ≤ z. The COPY loop at block 19 on (z − p).toNat, with n ≤ p ≤ z and t ≤ p + 1. **Every step past a nonzero byte uses `*p ≠ 0` at p ≤ z with hzero to get p < z** (D4's lookahead name[1] at block 1 and its move at block 2; the escape lookahead at blocks 12 and 23; the moves at blocks 15, 26
and 29), so no NoZ lemma is needed. The final zero (block 31) is stored at t ≤ z + 1 < Lq. The two early returns (blocks 6 and 17, -1) close by the default block. |
| CS4 | **Size: ≤ 600 lines and ≤ 10 builds** (proof builds plus reds), point estimate 450 lines and 6 builds (3 proof, 3 reds). Every build at P2 through ../saltbuild.sh, judged on its `saltbuild EXIT=N` line, on committed sources. |
| CS5 | **Three one-line reds, each committed with its pinned stopping LINE after the green proof and before its run.** R1: hroom not passed to the outer loop's lemma, so it stops at block 18's movechk probe of q (the first access of q0, before the first length byte). R2: hzero not passed to the count loop's lemma, so it stops inside that lemma at its first step that needs p < z (block 12's lookahead or block 15's re-entry, whichever the proof meets first). R3: the copy loop's conjunct t ≤ p + 1 not carried, so it stops at block 25's movechk probe of q (the copy's store). 0 errors in any other declaration. |
| CS6 | **Custody:** T at 736ada1 regenerates TL_cares_encode_fixed_mc.lean byte for byte; control: one byte appended reads DIFFER. |

**What would show this file wrong:** a hypothesis added to the claim (above all a 2^31 bound or a first-zero hypothesis); a library
line changed; more than 600 lines or 10 builds; a red that stops anywhere other than its pinned step. Each FALSE row is scored
as written, never re-worded after the build.

**Not in this pin:** p1's refutation at the census witness `\.` (row 709 step 3), the value (step 4), item 5 at L2 (step 5).
