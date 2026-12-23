# RESULTS-CARES-WHOLE-X86-S3C1 — STATUS-vir row 801, stage S3c-1: the FRONT of the whole of c-ares `ares_create_query` in range, and the generic gep-chain join rule

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-S3C1 as pinned (7ced09b). Three logs of record:
bf-813 (green), bf-814 and bf-815 (reds). **All six predictions HOLD.**

## Verdict
- **The front of the whole is in range** at stage 3 (`SrcInRange`): blocks 0–3 and 6–14, with the skeleton's 4 and 5.
  - **`w0F`**: block 0 is in range on every store whose name region has length Ln ≤ 2^60, from any state. Its hypothesis is
    block 15 in range at the state the front leaves.
  - This covers the strlen loop (bounded by its own load), the size computation and its ENOMEM arm, the header memset
    (its test decided per case), and the header's id, flags, QDCOUNT and ARCOUNT bytes.
  - Every block's jumps were checked against T's term by the generator before any Lean.
- **A generic rule for T's `--gep-chain` join** (S2B/SrcGc.lean; it names no program). The poison join's rule `srcR_pj` rests
  on its load at −1 never stepping. The gep-chain join's probe is a REAL load at the chain's offset − 1. `gc_head_ret` shows the
  head returns 0 on the same store whatever the index, because a load changes no store (`opStep_load_same`).
  - Before this stage, no stage-3 proof had met such a join. The front has two (b13, b14) and class D has two more (b46, b51).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| C1 | bf-813 `Brownfield.S2B.SrcWj2`: `saltbuild EXIT=0`, 0 errors (`:L:C: error` 0, `^error` 0), 0 `sorry`, module 12 s. All 15 axiom lines (SrcGc's 3, SrcWj2's 12) on `[propext, Classical.choice, Quot.sound]`. SrcGc was replayed from bf-811's build of the same bytes (pinned unchanged) | **HOLDS** |
| C2 | 0 timeout lines | **HOLDS** |
| C3 | w13R and w14R closed with `vrunRSNJG` inside C1. Without the rule they did not (bf-808) | **HOLDS** |
| C4 | bf-814 `attempts/SrcWj2Red.lean`, after bf-813: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0), at **22:50**, "Application type mismatch" | **HOLDS** |
| C5 | bf-815 `attempts/SrcGcRed.lean`, after bf-813: `saltbuild EXIT=1`, TWO errors (`:L:C:` 2, `^error` 0), at **23:25** and **40:33**, each "Application type mismatch" at a `refl` close | **HOLDS** |
| C6 | 9 logs for S3c-1: 6 declared probes (bf-807–bf-812) and 3 of record | **HOLDS** |

## How it was found (the probes, none of record)
- bf-807 read the forms before anything was written. b1's load leaves `0 ≤ 0 + len.toInt` and `0 + len.toInt < ↑Ln`, and
  the deciding stepper decides b7's test from a `toNat` fact. So the two loops' measures were written against what the stepper
  produces.
- bf-808 ran the whole first draft. 12 of 14 front declarations closed. b13 and b14 stopped at their first gep-chain join; it
  was read as a missing rule, not as cost (readings 5,882 and 6,484). w0F had an arity slip of mine: lemmas that drop the q
  binder were passed q.
- bf-809 to bf-811 were SrcGc's three drafts. Two failed in `opStep_load_same`: a renamed store, then opStep's `.m` arm, closed
  by `contradiction`. `gc_head_ret` and `srcR_gc` elaborated as first written.
- bf-812 was the full front, counted: max w13R 169,574, then w14R 153,598 and w10R 141,841.

## Limits
- The front's last hypothesis is block 15 at q = 0 and name.addr = 0, for every len and w6. S3b's `w15R` gives it from `H46`
  (0 ≤ 0 ≤ 0 ≤ Ln). That composition, and `H46` itself, belong to S3c-2 (class D: b46 and b51 cut, the OPT memset, b52's
  selects) and S3d.
- w13R's margin is 15 % (169,574 of 200,000), measured with the kernel skipped.
- The memset red tests the counter's step at one block. The strlen loop's measure has no separate red: a wrong step there
  fails the `ih` call's `rfl` or its measure's omega in every green build.
