# STATUS-vir row 534, stage 4: adler32_z's tail and the WHOLE value claim — scored (PREDICTIONS-ADLER-VALUE-4 VD1–VD5)

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`. The predictions (39ebe74) precede every stage-4 proof
and mutant in the tree. The writer is also the builder. **A non-author read is OWED.**

**The result:** `adler_value`, the FULL functional correctness of zlib's adler32_z (an unmodified 31-block, 5-loop C function,
through T's unmodified term), on [propext, Classical.choice, Quot.sound] (bf-119). For every len < 2^64, every 64-bit adler
(with b0 < 65521 when len = 1, a sufficient bound) and every cell contents f, from a region of at least len cells at buf:
- no run faults;
- every finishing run returns zlib's Adler-32 of the len cells continued from adler (AdlerSpec's `adlerVal`, RFC 1950 §9's
  update);
- every finishing run leaves the region unchanged.
**buf is NON-NULL** (it holds a capability; T's C2 fold). At Z_NULL the C returns 1, and the theorem says nothing there; its
docstring says so. The six value files total 728 lines at ebac06c (this file's scoring commit), inside the price's 550–800. **VD1–VD5 all HOLD.**
[CORRECTED 2026-12-01 by the 118th head, evidence READ-534-345 N2: "five" was a miscount (AdlerSpec, StepperV, V1–V4 are six),
and the total is 732 at 7126e9a and since, after READ-534-2's non-null docstrings added 2 lines each to V1 (143) and V2 (138).]

## The statement, as printed (bf-121, attempts/AdlerV4Statement.lean)
```
Brownfield.adler_value : ∀ (adler b : ℤ) (L : ℕ) (f : ℤ → ℤ),
  ∀ len < 2 ^ 64,
    len ≤ L →
      (len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521) →
        VIRL2.Triple (VIRL2.RegionAt b L f) (Brownfield.eAdler adler b ↑len)
          (Brownfield.PostV b L f (BitVec.ofNat 64 (Brownfield.adlerVal (BitVec.ofInt 64 adler).toNat f b len)))
'Brownfield.adler_value' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The builds (4, all P2, each on committed sources, each log gated on 0 home-path hits)
- **bf-118 EXIT=1** (sources c1abe37). The tail loops are green: `y23` is on the three axioms.
  - ONE error, at x0's `refine jA (x16 …)`. x0 handed x16 its own retval, but **block 0 resets retval to 0** (the same reset that
    stage 1 met for buf's offset).
- **bf-119 EXIT=0, GREEN** (sources aa251e6): x16's retval is unified from the jump. `adler_value` and `y23` are on the three
  axioms, with 0 errors in both orders and 0 sorryAx.
- **bf-120 EXIT=1, mutant M6** (attempts/AdlerV4Mut6.lean, a one-line sed: `hb0` deleted): ONE error, at :164, the len = 1 case,
  `Unknown identifier hb0`. This is a USE check only, as predicted. Necessity is on the object: native control (ii), b0 = 65535,
  differs; READ-534 F1 found the first failing b0 at 65522.
- **bf-121 EXIT=0:** the statement print above.

## What the proof is (GreenAdlerV4.lean, 172 lines)
- **The tail lemmas:**
  - `y29`: return and pack, as stage 1's v5.
  - `y28`: the two urems, which make the congruences exact.
  - `y26`: the byte loop, induction, one `inv_step` a trip.
  - `y24body`: ONE tail-16 trip, 16 `inv_step`s by `repeat`.
  - `y23`: strong induction on la.
  - `y21`: la = 0 goes straight to 29, where stage 3's "reduced" disjunct makes the values exact; else 22, then the tail.
- **The long entry:** `x0` runs blocks 0 → 6 → 8 → 15 into `x16` at j = 0, with `H21 := y21`. `adler_value_long` covers
  len ≥ 16.
- **The whole claim splits on len:** 1 (`adler_value1`), < 16 (`adler_value_short`), ≥ 16 (`adler_value_long`).

## Scores
| id | result | verdict |
|---|---|---|
| VD1 | The statement prints as predicted, with no other hypothesis on adler or f, on the three axioms. | **HOLDS** |
| VD2 | The tail-16 loop closes through the per-trip `y24body` by the same `repeat (refine inv_step …)`, and the byte loop with one inv_step a trip. 0 `set_option`. StepperV and stages 1–3's files are unchanged since 1a59d45 (`git diff --stat` empty) at the scoring commit, ebac06c; 7126e9a then changed V1's and V2's docstrings only (comment lines, re-built green as bf-122; READ-534-345 N1). | **HOLDS** |
| VD3 | GreenAdlerV4 has 172 lines (≤ 250). AdlerSpec 58, StepperV 87, V1 141, V2 136, V3 134 and V4 172 total **728** (≤ 800) at ebac06c; **732** at 7126e9a and since (V1 143, V2 138; READ-534-345 N2). | **HOLDS** |
| VD4 | M6 has one error, at the len = 1 case. | **HOLDS** (a use check) |
| VD5 | 4 builds (bf-118 … bf-121) ≤ 12, all `ticket P2`, each on committed sources (c1abe37, aa251e6, then the M6 commit). | **HOLDS** |

## Row 534 across its four stages (the price was 550–800 lines and 10–25 builds)
- **Lines:** 728 (732 after 7126e9a's docstrings, READ-534-345 N2), against row 530's 276-line safety proof (about 2.6×). The price said "about 2×", plus the spec and no-wrap lemmas.
- **Builds:** 17 (bf-105 … bf-121; 6 + 4 + 3 + 4 by stage): 4 green builds (bf-107, 111, 116, 119), 4 red builds of the green
  (bf-105, 106, 115, 118; each fixed without a raised limit), 6 mutants and 3 statement prints. [CORRECTED before any quote:
  this line first said "21" and "7 were red", typed from memory; the log census reads 17.]
- **New stepper rules:** one, `ite_cases`. The rest is arithmetic: `pack16`, the masks and the no-wrap adds.
- **The open risk the price named (DO16) cost heartbeats per declaration, once** (stage 3's bf-115). Stage 4 avoided it by
  construction.
- **Stage 5 (the price's "red: the value refuted by a concrete run at a wrong spec") is NOT done.** A value refutation at L2 needs a
  value-carrying form of `s1_nostick` (a finishing L2 run's value is the S1 run's), which the library does not have. It stays
  queued with its price. Meanwhile the spec's discrimination is measured on the object: evidence's exhaustive C sweeps
  (READ-534, READ-534-2) and the native controls.

**What would show this file wrong:** a score that does not re-drive from bf-118 … bf-121, or a mutant that is not a one-line sed of
GreenAdlerV4 at aa251e6.
