# STATUS-vir row 534, stage 1: adler32_z's VALUE on the `len == 1` path — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, at PRICE-ADLER-VALUE's default stage 1 ("the spec file
and the len == 1 path (one byte, both MOD branches)"). **When this file is committed, no spec file, no value lemma and no mutant is
in the tree.** The writer is also the builder.

## A correction to the price, read from the C before any proof
PRICE-ADLER-VALUE Add. 1 says the value claim needs both halves valid (a0 < 65521 and b0 < 65521). On the `len == 1` path only
**b0 < 65521** is needed:
- The adler half: a0 ≤ 65535 and d ≤ 255, so a0 + d ≤ 65,790 < 2 · 65521. One conditional subtraction always gives (a0 + d) mod 65521.
- The sum2 half: after that, adler < 65521. So sum2 + adler < 2 · 65521 exactly when b0 < 65521. Add. 1's red case (b0 = 65535)
  is the case where one subtraction is not enough.
This stage predicts the sharper precondition (VA3) and tests it against the native C (VA1, input iii).

## The objects
- `Brownfield/AdlerSpec.lean`: the spec, from zlib's definition of Adler-32 (RFC 1950 §8), written WITHOUT reading T's term.
  - Inputs: `av` (the 64-bit adler as a Nat), the cells `f`, the base `p` and the length `n`.
  - `byteN x := (BitVec.ofInt 8 x).toNat` (the cell's low byte, as the C's `Bytef` load reads it).
  - `sumA f p n = Σ_{i<n} byteN (f (p + i))` and `sumB a0 f p n = Σ_{j<n} (a0 + sumA f p (j + 1))`, both by recursion on n.
  - With a0 := av % 65536 and b0 := av / 65536 % 65536: A := a0 + sumA, B := b0 + sumB a0, and
    `adlerVal av f p n := (B % 65521) · 65536 + A % 65521`.
  - The packing is ARITHMETIC (· 65536 +), not the C's `| (sum2 << 16)`. The bridge is a lemma, so the spec is not a transcription
    of the code.
- `Brownfield/StepperV.lean` (GENERIC, no program named):
  - `ite_cases`: a branch where each arm receives the branch's Boolean as a hypothesis (row 530's `ite_both` gives neither arm
    the condition, so it cannot carry a value).
  - `vstepV`/`vrunV`: vstep/vrun without `ite_both`, so a run STOPS at a branch the context cannot decide.
  - The BitVec→Nat facts: the low and high 16-bit masks, and the pack `x ||| y <<< 16 = ofNat (y · 65536 + x)` for halves < 2^16.
- `Brownfield/GreenAdlerV1.lean`: the value-carrying block triple `TV` (row 530's `TA` with the postcondition
  `PostV b L f R := fun v σ => v = bv R ∧ RegionAt b L f σ`), the path's block lemmas, and the claim.
- `attempts/AdlerV1Mut1.lean`, `attempts/AdlerV1Mut2.lean`: the two mutants (VA5).
- `controls/adler-value-1/`: the native C's outputs at four inputs (main_adler.c + object-ADLER/adler32_z.c, clang -O0), with the
  command. The Lean checks of VA1 compare `adlerVal` with these printed numbers. The numbers are transcribed from that output file.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| VA1 | **The spec is zlib's:** `adlerVal` EQUALS the native C's result at (i) adler = 1 over the 9 bytes of "Wikipedia"; (iii) a0 = 65535, b0 = 0, one byte 255 (a0 INVALID); and (iv) a0 = b0 = 65520, one byte 255. It DIFFERS at (ii) a0 = 65520, b0 = 65535, one byte 0 (Add. 1's red). Each check closes by `decide` at the default limits. | the bf log; controls/adler-value-1/out.txt | an equality fails at (i), (iii) or (iv), or holds at (ii), or a raised limit is needed | blind |
| VA2 | StepperV.lean is at most 60 lines, names no program, and every lemma in it prints the standard three axioms. Nothing in it uses `bv_decide` (that tactic's proofs ride `Lean.ofReduceBool`). | `wc -l`; the axiom prints | over 60 lines, a program named, or a fourth axiom | blind |
| VA3 | **The claim:** `adler_value1 (adler b : Int) (L : Nat) (f : Int → Int) (hL : 1 ≤ L) (hb0 : (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521) : Triple (RegionAt b L f) (eAdler adler b 1) (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b 1)))` closes on [propext, Classical.choice, Quot.sound]. Its ONLY hypothesis on adler is b0's bound (a0 is free), and it has none on f. | the statement as printed; the axiom print | a hypothesis on a0 or on f is needed, or a fourth axiom | blind |
| VA4 | The path is block lemmas for blocks 0, 1, 2, 3, 4, 5 and 30, each ≤ 30 lines. The two VALUE branches (block 1: adler ≥ 65521; block 3: sum2 ≥ 65521) are each split by `ite_cases`, and each of their 4 arms closes with the branch's hypothesis by omega after BitVec→Nat rewrites. There is no `decide` on a free value. GreenAdlerV1.lean is ≤ 180 lines. | the file; `wc -l`; `grep -c decide` | a block lemma over 30 lines, an arm closed another way, a `decide` on a free value, or > 180 lines | blind |
| VA5 | **The reds (mutants of the green, each one stage):** (M1) the block-3 lemma with its bound `sum2 + adler < 2 · 65521` relaxed to `< 3 · 65521` fails INSIDE that lemma, in the subtract arm (the one-subtraction-is-the-residue step); its callers still elaborate. (M2) the claim with `hb0` deleted fails ONLY at the obligation that hands block 1 sum2's bound. Each mutant's errors are in that one place. | the two mutants' bf logs (first error line) | a mutant that builds green, or fails somewhere else | blind |
| VA6 | At most 12 builds for the stage, at P2, each judged by its `saltbuild EXIT=` line. Each log is gated on zero home-path hits before it is added. | the logs | more than 12 builds | blind |

**What it tests:** whether the stepper carries a VALUE postcondition through T's unmodified term with one generic addition
(`ite_cases`), and whether the C's single subtraction needs exactly the precondition the arithmetic says (b0 only).

**What would show this file wrong:** a row edited after a proof file or a mutant is committed into the tree.
