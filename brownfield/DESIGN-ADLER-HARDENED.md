# DESIGN — STATUS-vir row 747: adler32_z HARDENED (`--poison-join`), before any pin (no Lean)

Written 2026-12-05 by the 178th vir head on local branch `brownfield-layer`, after rows 745 (the sudo trio) and 746 (strlcpy), at
PRICE-HARDENED-NEXT item 4's request ("a design note on block 18 first"). Every figure re-derives from the command named (scratch).
Nothing here is a prediction.

## 1. Which term (a correction to the price's census)
The plain adler chain through x86 (GreenAdlerCv … X86Av) is over `TL_adler_cv`, printed at `--layer --no-default --cap-var`, with
NO `--movechk` (PREDICTIONS-ADLER-CV0); the movechk chain (GreenAdlerMC …) is not cap-var and does not reach x86. T, measured:
| flags added to the cv chain's | loads | `.letE` | `.letOp` | stores | statements |
|---|---|---|---|---|---|
| none (control: = Brownfield/TL_adler_cv.lean, `cmp` modulo the name) | 35 | 35 | 210 | 0 | 0 |
| `--poison-join` | 70 | 105 | 245 | 0 | **35** |
| `--poison-join --movechk-formed` | 70 | 105 | 245 | 0 | 35 (identical: `--movechk-formed` is inert without `--movechk`) |
| `--movechk --poison-join --movechk-formed` (the price's census) | 78 | 115 | 261 | 0 | 37 |

**The hardened twin of the cv chain is `--cap-var --poison-join`: 35 statements, one per load.** The price's 37 belongs to a
movechk term no adler proof walks. T ACCEPTED: 31 blocks, `arrays=[]` (no frame array, so no poison fill), 0 `FAULT`.

## 2. Where the statements are (tools/poison_census.py)
| block | statements | reads (offsets from the state's o) | L2 safety (GreenAdlerCv) | L2 value | stage 3 (SrcAv) |
|---|---|---|---|---|---|
| 1 | 1 | `o + 0` | `b1` | V1 `v1` | `z1B` |
| 11 | 1 | `o + 0` | `b10` | V2 `w10` | `z11` |
| 18 (NMAX's DO16) | **16** | `o + 0` … `o + 15` | `b18body` (one trip, its own lemma since bf-125) | V3 `x18body` | `z18` over `z18p1..p3` (cut in three) |
| 24 (the tail's DO16) | **16** | `o + 0` … `o + 15` | `b23` (the loop lemma steps one trip INLINE) | V4 `y24body` | `z24` over `z24p1..p3` |
| 27 | 1 | `o + 0` | `b26` | V4 `y26` | `z27` |
The whole-body token diff (scratch body_tokdiff.py) does not separate cleanly here: 16,789 → 20,884 tokens over 304 hunks, with
two 529-token replaces where difflib misaligns the repeated DO16 bodies. **The pin owes a per-block token diff** (a seat
card), block 18 and 24 each against their plain block.

## 3. What the port needs beyond renames
- **Byte facts.** One per read in the stepper's simp-normal form (a seat card): a DO16 trip needs 17 one-line facts
  (`b + o` beside `b + (o + 0)`, then `b + (o + 1)` … `b + (o + 15)`), each from `hbyte` and the trip's `ho : 0 ≤ o`,
  `hoL : o + 16 ≤ L`; blocks 1, 11, 27 need 2 each (`b + o`, `b + (o + 0)`). Two trips × 17 at each layer that reads.
- **Two steppers the tree lacks.** GreenAdlerCv walks with the OLD `vrun` (38 uses), and StepJ has a twin only for `vrunV`, so
  the hardened safety file needs a `vrunJ` (`vstep`, then StepJ's `letIteT_rule` alternative, as `vstepVJ` is built). SrcAv uses
  `vrunRSN` (32, twin `vrunRSNJ` exists), `vstepRSN` by hand (8, twin `vstepRSNJ` exists) and `vrunRSA`/`vstepRSA` (2 + 2, NO
  twin). Row 746's StepJS is the pattern (a seat card): one new macros-only module, `vrunJ` and `vrunRSAJ`.
- **The named risk is heartbeats in the two DO16 trips,** at every layer: each trip now steps 16 more statements with 17 facts
  in context. History (a seat card): two trips in one declaration timed out (bf-115); one trip held, then tipped when
  `--movechk` added a probe per trip (bf-125); stage 3 already needed a three-way cut (`z18p1..p3`). And block 24's L2 safety trip
  sits INSIDE the loop lemma `b23`, not in a body lemma.

## 4. The design (arms, with the recommendation)
- **(R) Restructure first, then measure:** before any pin, the hardened copy of GreenAdlerCv takes block 24's trip out of `b23`
  into its own `b24body` (b18body's shape, a continuation hypothesis), a hand edit to the generated hardened file only. Then a dry
  attempts copy of every file holding a DO16 trip (GreenAdlerCvJ, V3, V4, SrcAv's six parts) is measured with `#count_heartbeats`
  under `Elab.async false` (row 746's bf-614 method), per declaration.
- **(A) A disclosed budget** on a trip declaration over 200,000 at its measured need: rows 745/746's taken arm (y12R, y9R, s3R),
  legal for a measured exception, and the cheapest.
- **(B) A cut** of the trip into two half-trips (8 reads each, the second spliced verbatim: a seat card): the card's
  default, more surgery, and the only arm if a measured need exceeds 400,000 (arm A's ceiling at row 536 was not enough, bf-231).
**Recommendation: (R), then (A) where the measured need is under 400,000 and (B) above it,** with every measurement committed
before its pin.

## 5. The price
Stage 0 (GreenAdlerCvJ + V1..V4 + the probe + the new macro module; the b24body restructure; one measurement): 3–6 logs. Stages
1–3 (SrcAv is 517 lines with six cut parts; one measurement; a cut if any part needs B): 3–8. Stage 4a: 2–3. The witness (X86WitAd
exists for the plain; a hardened twin by the generator pattern of rows 745/746): 2–4. **10–21 logs**, against the price's 20–40
(which counted 37 statements and no stepper reuse). The arm (B) branch is the top of the range.

## What would show this note wrong
a statement outside blocks 1, 11, 18, 24, 27; a stepper the hardened port needs beyond `vrunJ` and `vrunRSAJ`; a trip whose
measured need is under 200,000 at every layer (then (R) and (A) are unneeded and the price falls toward its floor).

## ADDENDUM 1 — the per-block token diff §2 owed (2026-12-05 17:24 PST; scratch block_tokdiff.py, poison_census.py's parser)
Each reading block of `TL_adler_cv` against the same block of the `--poison-join` print, tokens split on `( ) [ ]` and space:
| block | tokens | growth | `.load` | `.store` |
|---|---|---|---|---|
| 1 | 666 → 791 | +125 = 1 × 125 (one 124-token statement and its `)`; 20 single-token shifts) | 1 → 2 | 0 → 0 |
| 11 | 417 → 542 | +125 = 1 × 125 (11 shifts) | 1 → 2 | 0 → 0 |
| 18 | 2,950 → 4,950 | **+2,000 = 16 × 125** | 16 → 32 | 0 → 0 |
| 24 | 2,979 → 4,979 | **+2,000 = 16 × 125** | 16 → 32 | 0 → 0 |
| 27 | 417 → 542 | +125 = 1 × 125 (11 shifts) | 1 → 2 | 0 → 0 |
So each DO16 block grows by exactly its 16 statements and nothing of another kind. Inside blocks 18 and 24 difflib still aligns
the repeated loads badly (one 573-token replace each), so the exact check there is the arithmetic, not the hunk list.

## ADDENDUM 2 — stage 3's cut parts are GENERATED, and the generator refuses the hardened block (2026-12-05 17:45 PST)
- SrcAv's block-18 and block-24 parts (`z18p1..p3`, `z24p1..p3`) walk sub-terms of T's block printed by tools/split_block_cv.py at
  fixed binding counts (18 at 24 / 48 / 72; 24 at 25 / 49 / 73: four rounds of six bindings, block 24 one more). Measured in
  scratch: on `TL_adler_cv` the control `split_block_cv.py … 18 72` prints its LIVE/TEXT (rc 0); on the `--poison-join` print it
  **REFUSES at 18 72 and at 18 84 (rc 1, ".ite inside the suffix")**: its walk does not handle the `.ite` a poison statement binds.
  So stage 3 is not a rename: **the tool must first learn the poison statement** (walk it as one binding whose bound term carries
  its own inner binders, renumbering free indices through them), red first by its own selftest, and the hardened cut points
  re-derived (each statement adds one spine binder, so a round is seven bindings, not six; derive the counts from the term, never
  type them). +1–3 logs on §5's stage 1–3 range.
- The two stepper twins, as StepJS's pattern gives them (text for the pin, not yet a file):
  `macro "vstepJ" : tactic => `(tactic| first | vstep | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool,
  Const.ofL1] <;> vomega)))` with `vrunJ` over it (exactly `vstepVJ`'s second alternative), and `macro "vstepRSAJ"` = `first |
  refine srcR_mopA rfl rfl (inRL_of_noPrim rfl) (fun _ => ?_) | vstepRSNJ` with `vrunRSAJ` over it (`vstepRSA` with `vstepRSN`'s
  hardened twin as its fallback).

## ADDENDUM 3 — tools/split_block_cv.py learns the poison statement; the hardened cuts derived (2026-12-05 17:47 PST)
- **The change** (this commit): ONE `.ite` is accepted, the bound term of a `.letE` whose test is exactly T's poison test
  (`0 ≤ v ∧ v ≤ 255`); it binds nothing, so the statement is one spine binding, its arms walked at their depth. Every other `.ite`
  is still refused.
- **Its checks** (scratch split_ctl.sh, before and after): the six plain cuts SrcAv uses (18 at 24 / 48 / 72, 24 at 25 / 49 / 73)
  print **byte-identical** output after the change (`cmp`); a real branch still REFUSES after it (the plain block 1 from binding
  0, and the hardened block 1, whose suffix holds a poison statement AND the block's branch); before the change the hardened
  block refused at 18 72 and 18 84 (ADDENDUM 2): the backward red.
- **The hardened cuts, derived** (scratch round_starts.py, the tool's own parser: the spine index of each round's cap binding
  before its byte load): plain block 18 has 96 spine bindings with rounds 4 / 8 / 12 starting at 24 / 48 / 72 and block 24 has 97
  with 25 / 49 / 73, which are SrcAv's cuts (the control); the hardened blocks have 112 and 113, a round is seven bindings, and the
  same rounds start at **28 / 56 / 84** (block 18) and **29 / 57 / 85** (block 24). At those cuts the extended tool prints (rc 0)
  LIVE lists of the plain's shape (the two newest bindings, block 24's `binding0`, the state, the fix atom).

## ADDENDUM 4 — a CORRECTION to §3, §4's "what would show this note wrong" and ADDENDUM 2 (2026-12-05, the 179th head, row 748)
- **`vrunRSA`/`vstepRSA` are DEFINED in SrcAv and used 0 times** (tools/SrcAv.lean.template: the two `macro`/`syntax` lines and
  their `macro_rules`; no proof line names either). §3's "`vrunRSA`/`vstepRSA` (2 + 2, NO twin)" counted the definition lines,
  so no `vrunRSAJ` was owed: SrcAvj keeps the local macro, renamed, over `vstepRSNJ`, and walks with `vrunRSNJ` (StepJ's, existing)
  as SrcAv walks with `vrunRSN`. The one new stepper was `vrunJ` (S2B/StepJB). PREDICTIONS-HARDENED-AJ-0 and -AJ-1 state this.
- What stage 3 owed instead was a COUNT: each DO16 part's hand `iterate 22 (vstepRSN; …)` became `iterate 38 (vstepRSNJ; …)`
  (a poison statement costs 4 in-range steps), shown exact by AJ-1's red B.
- The row's outcome (RESULTS-HARDENED-AJ-0 … AJ-3): 13 logs against §5's 10–21; (R) taken; arm (A) on twelve declarations
  (measured 227–303k), no cut (B).
