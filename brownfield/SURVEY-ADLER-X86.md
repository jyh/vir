# SURVEY — STATUS-vir row 588: the price of adler32_z through the x86 edge (a measurement, not a prediction)

Written 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, after row 586 (unesc_x86) and row 583 step 1 (G).
**A survey:** nothing here is pinned. Each stage of row 588 gets its own predictions before its first build, as row 586's did.

## The term
adler's green proofs (GreenAdler, GreenAdlerV1–V4: `adler_safe`, `adler_value`) are over `tl_adler`, whose flags are T's
`--layer --no-default` (object-ADLER/CMD.txt). No movechk: adler has no stores. Row 588's stage 0a is that term plus `--cap-var`.

## The block map (tools/block_map.py object-ADLER/adler32_z.O0.ll --layer --no-default --cap-var --all-ops)
- 31 blocks (30 tested and a default); 173 `.m` ops and 35 loads in the dispatcher, 0 stores, 4 `.prim .not` conditions (blocks 10,
  19, 21 and 26).
- **Control against SURVEY-S2B-NEXT §1** (adler32_z: 175 `.m`, 35 loads): 173 plus the entry's two `ofInt`s is 175, and 35 loads
  is 35. The two instruments agree.
- **The cost is in two blocks:** block 18 has 64 `.m` and 16 loads, and block 24 has 65 `.m` and 16 loads. These are the DO16
  unrolls. Every other block has ≤ 4 `.m` and ≤ 1 load.

## What it implies (reading, for the stage pins)
- **Stage 0b (the green port onto the cap-var term)** goes through tools/cv_port.py with an adler config. adler's proofs use the
  StepperV route (`vrunV`, `inv_step` per byte, `repeat (refine inv_step …)` per DO16 trip; RESULTS-ADLER-VALUE-*). Each of the 35
  loads gains one inserted `letE (ret <cap projection>)`, which vstepV takes by `letRet_rule`. The cost per DO16 trip grows by 16
  steps. RESULTS-ADLER-VALUE's per-declaration budget had ONE DO16 trip per lemma (a card in the seat's memory),
  so the risk is a trip lemma tipping over its budget. The cure is a split of the trip, never a raised limit.
- **Stage 1 (TypingB):** TypedS has no store clause to need. Its load clause and the `.m` clause cover adler. Instance file only.
- **Stage 3 (SrcInRange)** is the price driver: crc32's took bf-208..243, driven by 90 `.m` with ONE 55-binding block at the
  limit. adler has TWO blocks of 64–65 `.m`. Plan:
  - one block per declaration, as row 586's SrcUv;
  - blocks 18 and 24 each CUT into at least two declarations before the first build, by tools/split_block_cv.py (crc32's s4/s4b)
    or a 16-load-per-part split;
  - the 4 negated tests use SrcRN's vrunRSN (row 586);
  - the loop invariants (n and len bounds) come from adler's own value proof (InvV) where needed. Read the map's jump tuples first.
- **Stage 4** is one application of G (S3.B.G.compile_x86_noovf, RESULTS-X86-GEN) plus the value rewrite, as unesc_x86_of_gen.
  So no per-program composition is written.
- **The order:** stage 0a → 0b → 1 → 2 → 3 (the cuts pinned in its predictions) → 4 by G.
