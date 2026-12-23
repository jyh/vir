# STATUS-vir row 534, stage 2: adler32_z's VALUE on the `len < 16` path — scored (PREDICTIONS-ADLER-VALUE-2 VB1–VB7)

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`. The predictions (bb23edc) precede every stage-2 proof,
control and mutant in the tree. The writer is also the builder. **A non-author read is OWED.**

**The result:** `adler_value_short`, over T's unmodified term, green on its FIRST build (bf-111, standard three axioms). For every
len in {0, 2, …, 15}, EVERY 64-bit adler (no precondition on either half) and every cell contents f, from a region of at least
len cells at buf, adler32_z does not fault, and every finishing run returns zlib's Adler-32 of the len cells continued from
adler (AdlerSpec's `adlerVal`) and leaves the region unchanged. The loop carries the value with the spec's sums as opaque atoms.
**VB1–VB7 all HOLD**, VB5 with a note on M3's manner.
**buf is NON-NULL here** (it holds a capability; this is T's ASSUMED NON-NULL, C2: block 6's `buf == Z_NULL` test is folded to
false). At buf = Z_NULL the C returns 1 (zlib's initial-value call, `adler32(0L, Z_NULL, 0)`), and this theorem says nothing
there. [ADDED 2026-12-01, evidence READ-534-2 F1: the statement and its docstring did not say it.]

## The statement, as printed (bf-114, attempts/AdlerV2Statement.lean)
```
Brownfield.adler_value_short : ∀ (adler b : ℤ) (L : ℕ) (f : ℤ → ℤ),
  ∀ len < 16,
    len ≠ 1 →
      len ≤ L →
        VIRL2.Triple (VIRL2.RegionAt b L f) (Brownfield.eAdler adler b ↑len)
          (Brownfield.PostV b L f (BitVec.ofNat 64 (Brownfield.adlerVal (BitVec.ofInt 64 adler).toNat f b len)))
'Brownfield.adler_value_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The builds (4, all P2, all on committed sources, each log gated on 0 home-path hits)
- **bf-111 EXIT=0, GREEN** (sources at 2713ff5): `w10` and `adler_value_short` on [propext, Classical.choice, Quot.sound], with
  0 errors in both orders and 0 sorryAx. VB6's two `decide`s pass. GreenAdlerV1 is rebuilt green under the grown StepperV.
- **bf-112 EXIT=1, mutant M3** (attempts/AdlerV2Mut3.lean: the postcondition over `len + 1` bytes): ONE error, at :122:13, the
  `refine jA (w0 …)` that hands the halves to block 0. It is "maximum recursion depth has been reached": the unifier unrolls
  `sumA`/`sumB` at `len + 1` trying to match `packV A B`. This is a failure to unify, but not the clean type mismatch I had in
  mind.
- **bf-113 EXIT=1, mutant M4** (attempts/AdlerV2Mut4.lean: block 12's `adler < 2 · 65521` relaxed to `< 3 · 65521`): ONE error,
  at :44:63, w12's subtract arm (`had2`: `ad - 65521 = A` by omega). omega's counterexample has quotient ≥ 2, that is
  adler ≥ 131,042. The caller (the loop exit, `all_goals omega`) proves the relaxed bound.
- **bf-114 EXIT=0:** the statement print above.

## What the proof is (GreenAdlerV2.lean, 136 lines)
- **Block lemmas:**
  - w14: `urem`, then the pack, through `BitVec.toNat_umod` and `pack16`.
  - w13: `adler -= BASE`.
  - w12: block 12's value branch, the stage's one `ite_cases`.
  - w0: blocks 0 → 6 → 8 → 9, each decided by the stepper from `l.toNat = len`.
- **The loop, w10 (40 lines; [CORRECTED, READ-534-2 N1: first "42"]):** induction on the remaining count. At j bytes read the invariant is
  `ad = a0 + sumA f b j`, `s2 = b0 + sumB a0 f b j`, `ad ≤ 65535 + 255 j`, `s2 ≤ 65535 + 70000 j`, `o = j` and `j + la = len`.
  - The successor step is a `show` of the spec's own unfolding (`sumA f b (j + 1)` ≡ `sumA f b j + byteN (f (b + j))`), then omega.
  - No lemma bounds the sums by induction. The bounds are invariant conjuncts.
- StepperV gains `toNat_add_zext8w` (+7 lines). AdlerSpec.lean is unchanged since bea5159.

## Scores
| id | result | verdict |
|---|---|---|
| VB1 | The statement prints as predicted, with no hypothesis on adler or f, on the three axioms (bf-111, bf-114). | **HOLDS** |
| VB2 | w10 closes by induction on the remaining count under the linear invariant, with no bound lemma on `sumA`/`sumB` and 0 `set_option`. | **HOLDS** |
| VB3 | One `ite_cases` (w12). The subtract arm closes from `adler < 2 · 65521`, the urem through `BitVec.toNat_umod`, and the pack through `pack16`. | **HOLDS** |
| VB4 | GreenAdlerV2 has 136 lines (≤ 200). StepperV gains +7 (≤ 10). AdlerSpec has 0 changes (`git diff --stat bea5159`). | **HOLDS** |
| VB5 | M3 has one error, at the predicted refine. Its MANNER is a recursion-depth failure, not a type mismatch, and that is recorded. M4 has one error, in w12's subtract arm, and its caller elaborates. | **HOLDS** (M3's manner noted) |
| VB6 | `adlerVal` = the native C at a0 = b0 = 65535: len 0 gives 917518, and len 15 of 255 gives 2020085503 (bf-111). | **HOLDS** |
| VB7 | 4 builds (bf-111 … bf-114) ≤ 10, all `ticket P2`. Sources were committed before each build (2713ff5, 3244a73). 0 home-path hits. | **HOLDS** |

## Findings
- **F1:** with stage 1, the value of adler32_z is now proved for **every len < 16**. len = 1 is proved under b0 < 65521, which
  is sufficient and not exact (READ-534 F1). Every other len < 16 needs nothing. The precondition zlib documents (a valid
  Adler-32) is sufficient everywhere so far. Some bound on b0 is necessary only at len = 1: native control (ii), b0 = 65535,
  differs. [CORRECTED 2026-12-01: this first said "len = 1 needs only b0 < 65521" and "necessary only for len = 1's b0".]
- **F2:** a loop's value invariant needed no new stepper rule and no `set_option`. The spec's recursive sums ride as opaque atoms,
  and their one-step unfolding enters through `show`, by definitional unfolding. Stage 3 (NMAX's 16-load blocks) is where the
  price note put the open risk: 16 such steps per trip.

**What would show this file wrong:** a score that does not re-drive from the four logs, or a mutant that is not a one-line sed of
GreenAdlerV2 at 2713ff5.

## Addendum 1 (2026-12-01, the 117th head): evidence READ-534-2 (seat d37eb64b93, @118,464,700), CONCUR, findings taken
- **F1 (MED), taken:** the result line above now says buf is non-null (T's C2 fold) and that at Z_NULL the C returns 1 and the
  theorem says nothing there. The same sentence is owed by stage 1 and by the assembled claim. The assembled `adler_value`
  (stage 4) carries it in its docstring from the start. GreenAdlerV1's and V2's docstrings get it after stage 4 is scored, because
  PREDICTIONS-ADLER-VALUE-4 VD2 pins those files unchanged until then. A hypothesis on b is not added: the model has no null to
  name, and the precondition's capability IS the assumption.
- **N1:** w10 is 40 lines, corrected. **N2:** M3 shows that the proof is not vacuous, not that the len + 1 postcondition is false.
  **N4:** stage 3's `InvV` carries its own s2 bound (2,000,000 per byte since the last reduction).
- The READ-534 census copy (RESULTS-ADLER-VALUE-2:59-61) was corrected at 493bfd5.
