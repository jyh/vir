# RESULTS — row 709 step 2: p2's writer is memory-safe at L2 (PREDICTIONS-CARES-SAFE, pinned at 9f3dc4f)

Scored 2026-12-04 by the 164th vir head on local branch `brownfield-layer`. **`cares_fixed_safe` is PROVED** (Brownfield/
GreenCaresSafe.lean, bf-358 `saltbuild EXIT=0`, 0 errors in both orders, no sorry): c-ares 1.12.0's writer, with its own
`size_t len` (ERRATUM E1), from a zero of name at any z inside its region and a room of z + 2 bytes, never faults over T's
unmodified `--movechk` term, keeps every stored pointer in its region, and leaves name unchanged. At z = the first zero that is
p2's sizing, strlen + 2. Axioms `[propext, Classical.choice, Quot.sound]` for `cares_fixed_safe` and `d4`.
**Score: 6 predictions; CS1, CS3, CS4, CS5 and CS6 HOLD; CS2 HOLDS on its library and op-fact clauses and is FALSE as written on
one detail (`room_lt` is not used).**

## Verdicts
| id | verdict | the reading |
|---|---|---|
| CS1 | **HOLDS** | The source states the pinned claim with the same binders (`q0 name z`, `Lq Ln`, `fq fn`, hz0, hzL, hzero, hroom; post `PostU name q0 Ln Lq fn`, sudo stage 1's, opened). No fifth hypothesis: no 2^31 bound, no first-zero hypothesis, nothing after z, nothing about the 63-byte rule. Axioms as above. |
| CS2 | **HOLDS on 0 library lines and ≤ 2 op facts; FALSE as written on "room_lt reused"** | `git diff 9f3dc4f HEAD` over Stepper, StepperV, Green, TLGreen, TLOps, Mop, GreenUnesc1, l1/ and l2/: **0 lines**. **0 new op facts** (≤ 2 pinned): the truncations, `bin add 64`, `cmp ult 64`, `sext 8 → 32`, `ofInt 64` and `toIntU 8` all step inside `vrunV`. `PostU` and `bv` are reused; **`room_lt` is opened and never used**: every room bound here is an `omega` over Int offsets (t ≤ m ≤ z, z + 2 ≤ Lq), with no BitVec size to unpack. |
| CS3 | **HOLDS** | Three strong-induction loop lemmas: d4 (block 4) on (z − m).toNat with 0 ≤ t ≤ m ≤ z; d8 (block 8) on (z − p).toNat with 0 ≤ p, m ≤ p ≤ z; d19 (block 19) on (z − p).toNat with m ≤ p ≤ z, 0 ≤ t ≤ p + 1. Every step past a nonzero byte gets p < z from hzero: block 1 (D4's lookahead: name[0] = '.' rules out z = 0, decided), blocks 12 and 23 (the escape lookaheads), blocks 15 and 26 (the re-entries, by p' < z) and block 29 (name := p + 1). No NoZ lemma. The final zero is stored at block 31 from block 30 (t ≤ m ≤ z) or from block 28 (t ≤ p + 1 ≤ z + 1), both < Lq. Blocks 6 and 17 return -1 through block 32. |
| CS4 | **HOLDS** | **306 lines** (≤ 600; the point estimate was 450). **9 builds** (≤ 10): six proof builds, bf-353 (skeleton, green) · bf-354 (copy loop, green) · bf-355 (count and outer loops, green) · bf-356 RED (3 causes) · bf-357 RED (1) · bf-358 GREEN; and three red runs, bf-359–361. Each `ticket P2` through ../saltbuild.sh on committed sources, judged on its EXIT line. The point estimate was 6 builds; the two reds cost three more. |
| CS5 | **HOLDS** | Pinned after the green and before any run (attempts/CARES-REDS.md, 4e2fd2a). R1 (bf-359): `EXIT=1`, **ONE error at :176**, as pinned. R2 (bf-360): `EXIT=1`, **ONE error at :216**, `Unknown identifier hz0`, as pinned (a naming red, declared so). R3 (bf-361): `EXIT=1`, **ONE error at :145**, as pinned. 0 errors elsewhere in each. **LIMITS:** (a) as row 543's R1/R3, no stuck goal is printed; R1's and R3's errors are the next step after a `vrunV` that stopped, so the stopping access is a difference argument (only htL, or only htp/h3, links t to Lq there). (b) R1's one-line form clears htL, hroom's consequence at block 18, rather than removing hroom from d4's signature; the mapping is written in the pin file. |
| CS6 | **HOLDS** | T at 736ada1 (run from scratch) regenerates TL_cares_encode_fixed_mc.lean: `cmp` EQUAL; control, one byte appended: DIFFER. |

## Disclosed
- **bf-356's third cause was a slip of mine that a card already names:** I copied tools/splice_entry.py's output into the
  `eCaresFixed_eq` line by hand and dropped one close paren (33 for 34). It was replaced by a script from the tool's own bytes.
  The other two causes were proof errors (a width written `Width.w8.n` in the goal, and block 0 re-initialising retval).
- The red file's R3 line: the mutant script printed :146; the pin, read from the file, says :145, and :145 is where it fired.

## What it does not say
- Nothing about the VALUE (the bytes written): PostU says only that q0 holds something. That is row 709's value step.
- Nothing about p1 (1.11.0's count): its writer is refuted at the census witness `\.` in a separate step.
