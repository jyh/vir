# STATUS-vir row 571: the static premises of S2B's `compile_refines_noovf` for crc32_z's typed term, and its link to `eCv'` — results against PREDICTIONS-S2B-STATICS (b952ea3, pin c94528e)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- the predictions b952ea3;
- StaticsCv.lean, the mutant, and SF5's pin, committed before any build (c94528e);
- bf-208 GREEN at the first build;
- bf-209, the mutant, RED.

**Every static premise of `compile_refines_noovf` now holds for `eTy crc len` over Γ₀ = `[tcap, tcap]` and vs =
`[cap g, cap b]`.** `ok2` holds given crc and len in range. The term the S2B chain compiles and the term the L2 proofs are about
are one term up to annotations, by the kernel, for every crc, len, g and b:
`cv_link : raiseT (lowerT (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len))) = CVS.eCv' crc b len g := rfl`.

## Scored
| id | measured | verdict |
|---|---|---|
| SF1 | `cv_ok2 (h1 : inRange crc = true) (h2 : inRange len = true) : Tm.ok2 (eTy crc len) = true`, on `[propext]`. The `show` exposed exactly the two range tests, and `cvBody_ok2` closed the rest by `rfl`. The control `ctl_ok2_big : Tm.ok2 (eTy (2 ^ 63) 0) = false` holds by `rfl`. | **HOLDS** |
| SF2 | `cv_hT_len` (the table's length is that of `eTy 0 0`'s) holds by `rfl`, and `cv_hT` by `decide` on the closed length. Both are on `[propext]`, and no length was typed in. | **HOLDS** |
| SF3 | `cv_good` and `cv_hlen`, on `[propext]`. | **HOLDS** |
| SF4 | `cv_link` holds by `rfl`, on `[propext]`. | **HOLDS** |
| SF5 | bf-209 is `saltbuild EXIT=1` and RED, at the pinned place: `:13:105: error: Type mismatch` (the `rfl`). **But it has 2 errors, not ONE.** The second, `:12:0: error: Not a definitional equality: the left-hand side … is not definitionally equal to the right-hand side`, is the same defect reported at the declaration. This toolchain reports a failed `theorem … := rfl` at both places, and the pin did not know that. **The red is real, and the count missed.** | **PART FALSE** (count) |
| SF6 | 62 lines, against ≤ 90. 1 build plus the mutant's one run. Everything is on `[propext]`. | **HOLDS** |

A slip, disclosed: SF5's first pin line was typed into the predictions before its column was computed. It said :13:113; awk gave a
1-based index of 106, so the 0-based column is 105. It was replaced in the same commit as the mutant (c94528e), before any run.
The commit message says so.

## What remains for the S2B route on crc32_z
- **The semantic premises** of `compile_refines_noovf`: `EnvRel` (Γ₀'s two caps against the word environment), `Layout`, `MemRel`
  (the two regions in the word memory), and `SrcInRange` (every atom the ⟶₂ run evaluates is in range).
- **Annotation erasure for ⟶₂:** `cv_link` is syntactic. Carrying rows 565 and 567's L2 results onto `instL … (eTy …)` needs ⟶₂ to
  commute with `raiseT ∘ lowerT`. This is a generic lemma over the step relation.
- **SURVEY §4 part (iii):** Driver and S3 for n caps and a `bits 64` result.

## Limits
- `cv_ok2` takes the range of crc and len as hypotheses. A caller with a 64-bit crc and len meets them, and the L2 statements take
  any Int.
- All `rfl`s carry `maxRecDepth 200000`, copied from the family; whether each needs it was not measured.
