# RESULTS — STATUS-vir row 588 stage 2: adler32_z's statics, env and value transfer (PREDICTIONS-ADLER-STATICS)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is a04ad42. StaticsAv, EnvAv, TransferAv and the red
attempts/StaticsAvMutL were written by tools/mk_s2_av.py and committed at ea79ec0, before any build.

**Three of S2B `compile_refines_noovf`'s four semantic premises hold for adler's typed instance, and its L2 value carries onto it.**
`Brownfield.S2BE.av_compile_noovf` compiles the instance by S1∘S2 against the scaled loader, with `SrcInRange` still open (stage
3). `Brownfield.S2BS.av_value_typed` says every returning ⟶₂ run of the typed instance returns `bits 64` of `adlerVal`, with the
region unchanged. Both are GREEN at the first build (bf-291) on the three axioms.

| id | verdict | receipt |
|---|---|---|
| AS1 | **HOLDS** | `av_ok2` by D6's `show` (bf-291), on [propext]. `ctlA_ok2_big` (adler = 2^63) is `false` by `rfl`, on [propext]. |
| AS2 | **HOLDS** | `av_hT`, `av_good`, `av_hlen` and **`av_link` by `rfl` with the one cap [cap b]**, each on [propext]. `av_good`'s proof is D6's with the pattern cut to one `rfl`. The linter notes that its `<;>` now has one goal (StaticsAv.lean:47:21, a style warning, recorded rather than silenced). |
| AS3 | **HOLDS** | `av_value_typed` from `AV.adler_cv_value`, with D6's proof text after the names. NO new ⟶₂ lemma; on [propext, Classical.choice, Quot.sound]. Its hypotheses are adler_cv_value's (hlen, hL, hb0) plus the frame (σ, σf, hP, hd, hwf). Elaboration inserted the `len : Nat` → `Int` casts; none is written in the file. |
| AS4 | **HOLDS** | **`envRel_cap1`** (new, generic) is on [propext, Classical.choice, Quot.sound], envRel_cap2's own axioms (EnvCv.lean:41). `av_compile_noovf` is on the three axioms, with `envRel_cap1 hb` the only one-cap premise. |
| AS5 | **HOLDS** | StaticsAvMutL (one line, :54) gave bf-292 `saltbuild EXIT=1` with **TWO errors, both on `av_link`**: :52:0 "Not a definitional equality" (the command opens at :52 with `set_option … in`) and :54:96 "Type mismatch" (the `rfl` term). 0 errors elsewhere. |
| AS6 | **HOLDS** | 63 / 38 / 54 lines (≤ 70 / 50 / 70). **2 builds** (bf-291 green, bf-292 the red; ≤ 3), `ticket P2`, on committed sources. Module times: StaticsAv 8.7 s, EnvAv 1.1 s, TransferAv 9.7 s. Each `maxRecDepth 200000` is the template's. `git diff --name-only --diff-filter=MDR a04ad42..HEAD` lists 0 files. |

## What happened
- The generator's counts did their job before any write. A scratch pass found three wrong typed counts and one ordering defect: the
  generic `(eTyU size k)` rename ate the `uv_link` block. Both were fixed in the tool before the pin.
- **One cap needed one new lemma, and nothing else.** `envRel_cap1` is `envRel_cap2` with the second `VRel.cap` dropped. Every
  other S2B premise is generic in the cap count, as the pin read from X86Gen.lean's G.

## Next (stage 3)
`SrcInRange` for adler's closed instance: every atom the ⟶₂ run evaluates is in range. This is the price driver. Blocks 18 and 24
carry 64–65 `.m` and 16 loads each (SURVEY-ADLER-X86), so each is CUT before the first build, and the four negated tests use SrcRN's
`vrunRSN`. Pinned first, with the block map read first.
