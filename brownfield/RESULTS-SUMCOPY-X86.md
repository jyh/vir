# RESULTS — STATUS-vir row 596, stage 4: sum_copy through the x86 edge, by G (PREDICTIONS-SUMCOPY-X86, e8fbb4b)

Scored by the 134th vir head on local branch `brownfield-layer`. The order:
1. the pin (e8fbb4b), with stages 2 and 3 committed but unbuilt;
2. X86Sf and SX6's red, by tools/mk_sumcopy_x86_red.py (9f1d57d);
3. stage 3's red, its two probes and its fix F1 (row 596 stage 3, RESULTS-SUMCOPY-SRC);
4. bf-320 green, fired only after stage 3's bf-319 read green;
5. bf-321 the red.

**`Brownfield.S2BX.sumcopy_x86` is PROVED at the FIRST build** (bf-320: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
X86Sf 1.5 s). `sf_noFaultP` and `sumcopy_x86` are on `[propext, Classical.choice, Quot.sound]`. `#stmt_id` reads
`S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.sumcopy_x86: IDENTICAL (the allowance fired 1 time(s))`.

**What it states:** every terminating source run of sum_copy's typed frame-cap instance is matched, at some x86 step count, by an
x86 state R3-related to a word run that ends `done` with `VRel … sfTr (valOf (b32 (sumTo f p (min n 16)))) ws`. Otherwise the
run takes S3's resource exit.
- The hypotheses about the program are BF5's contract (hn1, hn2, hL, hf), src's region (L cells, `RegionAt p L f`) and the
  frame's (16 cells of ANY contents g).
- The 16-cell buffer is a CALLER-PROVIDED region pb: the frame, passed first to the driver. The proved code does not carve it
  from rsp (DESIGN-ALLOC's first limit). This is in the theorem's docstring.

## Scored
| id | measured | verdict |
|---|---|---|
| SX1 | `sf_noFaultP` is green on the three axioms. Its proof is av_noFaultP's text after names: the obtain's `n` became `k` so as not to shadow sum_copy's n. It needed no casts. | **HOLDS** |
| SX2 | `sumcopy_x86` is PROVED by `intro`, ONE application of G, ONE `rw` by `sf_value_typed`'s first conjunct, and `exact`. G's arguments are exactly the pinned list: stage 1's three, stage 2's five with `envRel_cap2 hbR hsR` (the frame first), `loader_ok`, `sf_noFaultP`, and stage 3's `sf_srcInRange_typed n pb p (σ ⊎ σf)`. **No new S3, chain or composition lemma.** | **HOLDS** |
| SX3 | The program's hypotheses are greenF's four, the two lookups (`pb ↦ 16`, `p ↦ L`) and the precondition. **`inRange n` is DERIVED** (`Brownfield.SR.inRange_of` from hn1/hn2). **There is no stage-3 bound** (SC1), and no hypothesis about g. The rest are G's and the loader's (hw, hpl, hcl and the x86 side), as in adler_x86. | **HOLDS** |
| SX4 | `#stmt_id` IDENTICAL, the allowance fired once: sumcopy_x86's statement is G's at its own arguments, up to the one VRel value rewrite. | **HOLDS** |
| SX5 | **82 lines** (≤ 100). **2 runs** (bf-320 green at the first build; bf-321 the red; ≤ 3), each `ticket P2` on committed sources. Stage 4 edited 0 existing files. `git diff --diff-filter=MDR e8fbb4b HEAD` lists one: SrcSf.lean, stage 3's named fix F1 (1fb8cbd), which this pin's text anticipated ("a red in stage 2 or 3 reds this stage"). | **HOLDS** (stage-scoped, as CV4 and SY6 read their twins) |
| SX6 | attempts/X86SfMutV.lean (the value `rw` deleted), bf-321 `saltbuild EXIT=1`. **ONE error, at :75:13**: the final `exact ⟨mm, h⟩` (X86Sf's :76, one line up after the deletion), `Application type mismatch` on `h`. 0 errors in sf_noFaultP, and 0 in the other order. The mutant's `#stmt_id` still reads IDENTICAL, since its statement is intact. **G alone does not say WHAT is returned; the rewrite does.** | **HOLDS** |

## Reading
- **sum_copy is the FIFTH program through the x86 edge**, after crc32_z, strlcpy, D6 and adler32_z. **It is the first with a
  local buffer.** T's `--frame-cap` (row 593) made the buffer a caller region, and the edge took it UNCHANGED: G, TypingB,
  envRel_cap2 and `#stmt_id`. No compiler or IR copy was needed, as DESIGN-ALLOC's route (B) priced.
- **Together with row 599 (RESULTS-ALLOC-LINK):** from one store and under BF5's contract, T's DEFAULT term (alloc 16 … free) returns the
  same `b32 (sumTo f p (min n 16))` that this x86 claim's value names. So the value proved down to x86 is the C function's
  default translation's value, not only the frame term's.
- **Builds for sum_copy's chain (rows 593–596):**
  - stage 0a: 1 (bf-305);
  - stage 0b: 3 builds plus 1 probe (bf-306, bf-308, bf-309, bf-311; bf-310 withdrawn);
  - stage 1: 1 (bf-307);
  - stage 2: 1 plus the red (bf-312, bf-313);
  - stage 3: 2 plus 2 probes (bf-314, bf-316, bf-318, bf-319);
  - stage 4: 1 plus the red (bf-320, bf-321).
  That is 14 runs (1 + 4 + 1 + 2 + 4 + 2, counted from the list above), inside SURVEY-S2B-FIFTH's 10–17 band for a chain (its allocator line, 35–90, was not needed).

## Limits
- The buffer is a caller region (above). Heap allocation is not covered.
- Partial correctness: "every terminating run". The resource exit is S3's escape, as in every program before it.
- The link from T's alloc term to its frame term is closed for the VALUE at BF5's contract (row 599). Run-level refinement, arm
  (S), is priced and unbuilt.
