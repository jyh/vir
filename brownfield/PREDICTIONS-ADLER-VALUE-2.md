# STATUS-vir row 534, stage 2: adler32_z's VALUE on the `len < 16` path — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, at PRICE-ADLER-VALUE's stage 2 ("the `len < 16`
loop"), after stage 1 (RESULTS-ADLER-VALUE-1, a84948b). **When this file is committed, no stage-2 proof, control or mutant is in
the tree.** The writer is also the builder.

## The path (read from the IR and GreenAdler's safety proof)
Block 0 (len ≠ 1) → 6 (the folded null test) → 8 (`len < 16`) → 9 → the loop 10/11 (`while (len--) { adler += *buf++; sum2 +=
adler; }`) → 12 (`if (adler >= BASE)`) → 13 (`adler -= BASE`) → 14 (`MOD28(sum2)`, a true `urem`, then the pack) → 30.
It covers len = 0 and len = 2 … 15.

## Why no precondition is predicted
- adler ≤ 65535 + 15 · 255 = 69,360 < 2 · 65521, so block 12's one subtraction is always the residue, for ANY a0.
- sum2 is reduced by a true `%`, for ANY b0.
- Nothing wraps: sum2 ≤ 65535 + 15 · 70,000.

## The objects
- `Brownfield/GreenAdlerV2.lean` (imports GreenAdlerV1 for `TV`, `PostV`, `packV` and `v30`): block lemmas for 0, 12, 13 and 14,
  and the loop lemma for 10/11, by induction on the remaining count. The loop invariant at j bytes read:
  - `ad = a0 + sumA f b j` and `s2 = b0 + sumB a0 f b j`, with the spec's sums as opaque atoms and the successor step by `show`;
  - two LINEAR no-wrap bounds, `ad ≤ 65535 + 255 · j` and `s2 ≤ 65535 + 70000 · j`;
  - `o = j` and `j + la = len`.
- `controls/adler-value-2/`: the native C at two INVALID-halves inputs (a0 = b0 = 65535): len = 0, and len = 15 of byte 255. The
  Lean checks compare `adlerVal` with the printed numbers.
- `attempts/AdlerV2Mut3.lean`, `attempts/AdlerV2Mut4.lean`: one-line seds of the green (VB5).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| VB1 | **The claim, with NO precondition on adler:** `adler_value_short (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (hlen : len < 16) (hl1 : len ≠ 1) (hL : len ≤ L) : Triple (RegionAt b L f) (eAdler adler b len) (PostV b L f (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len)))` closes on [propext, Classical.choice, Quot.sound]. | the statement as printed (an audit run); the axiom print | a hypothesis on adler or f is needed, or a fourth axiom | blind |
| VB2 | The loop closes by induction on the remaining count under the invariant above. It is linear in j, needs NO lemma bounding `sumA`/`sumB` by induction, and needs no `set_option`. | the loop lemma; `grep -c set_option` | an extra bound lemma, a non-linear invariant, or a raised limit | blind |
| VB3 | Block 12's branch is the stage's only `ite_cases` split. Its subtract arm closes from `adler < 2 · 65521`. Block 14's `urem` reads through `BitVec.toNat_umod`, and the pack goes through `pack16`. | the file | another split, or a different route | blind |
| VB4 | GreenAdlerV2.lean is ≤ 200 lines. StepperV gains ≤ 10 lines (a zext-add with a wider bound than stage 1's `toNat_add_zext8`). AdlerSpec.lean is unchanged. | `wc -l`; `git diff --stat` | > 200, > 10, or any AdlerSpec edit | blind |
| VB5 | **The reds:** (M3) the claim's postcondition over `len + 1` bytes fails at ONE place, the `refine` that hands the halves to block 0 (the postcondition cannot unify), and nowhere else. (M4) block 12's bound `adler < 2 · 65521` relaxed to `< 3 · 65521` fails ONLY inside the block-12 lemma, in its subtract arm. Its caller (the loop exit) proves the relaxed bound by the same omega. | the two mutants' bf logs | a mutant green, or an error elsewhere | blind |
| VB6 | `adlerVal` EQUALS the native C at both invalid-halves inputs, by `decide` at the default limits. This is the C-side witness that the short path needs no precondition. | the bf log; controls/adler-value-2/out.txt | a disagreement | blind |
| VB7 | At most 10 builds for the stage, all at P2, each log gated on 0 home-path hits. Every proof file is committed BEFORE the build that judges it (stage 1's slip, bf-105/106, not repeated). | the logs; git log order | more than 10, or a build on uncommitted sources | blind |

**What it tests:** whether a LOOP carries a value invariant on the stepper with the spec's sums as opaque atoms, and whether the
short path's correctness is precondition-free, as the arithmetic says.

**What would show this file wrong:** a row edited after a stage-2 proof file is committed.
