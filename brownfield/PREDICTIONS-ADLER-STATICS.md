# PREDICTIONS — STATUS-vir row 588, stage 2: adler32_z's statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`, BEFORE any of the three files below exists and before
any build for them. Stages 0b (RESULTS-ADLER-CV) and 1 (RESULTS-ADLER-TYPED) are green. Row 586's stage 2 (RESULTS-SUDO-D6-STATICS)
is the template: adler has D6's two `ofInt .w64` binds (adler, len), but ONE cap (Γ₀ = [CAP_buf]) and a `bits 64` result.

## The object (three files and one red; namespaces as row 586's)
**tools/mk_s2_av.py** (committed with this pin) writes all four from row 586's StaticsUv, EnvUv and TransferUv by COUNTED
replacements (19, 6 and 14, plus 1 for the red). Each replacement must occur exactly its stated count, or the tool refuses and
writes nothing; a residue check refuses D6's names or prose. The NEW text is on the `new` side of a replacement, whole: adler's
statements, the one-cap lists, and `envRel_cap1`. Every proof body is the template's after the renames.
- **`Brownfield/S2B/StaticsAv.lean`** (`Brownfield.S2BS`), 63 lines:
  - `avBody`, under the two binds;
  - `av_ok2 adler len`, from `inRange adler` and `inRange len`, with D6's `show`; the control `ctlA_ok2_big` (adler = 2^63);
  - `av_hT_len`, `av_hT`;
  - `av_good b : Good [.const (.cap b)]` and `av_hlen b`, one cap. The proof is D6's, with `rcases hw with rfl | rfl` cut to
    `rfl` for the one-element list;
  - `av_link : raiseT (lowerT (instL 0 [.const (.cap b)] (eTyA adler len))) = AV.eAv' adler b len` by `rfl`.
- **`Brownfield/S2B/EnvAv.lean`** (`Brownfield.S2BE`), 38 lines:
  - **`envRel_cap1`**, NEW and generic (it names no program): EnvCv's `envRel_cap2` with the second `VRel.cap` dropped, so
    `EnvRel T lay σ [tcap] ([cap p].map valOf) [lay p, n]` from `EnvRel.cons (VRel.cap hp) .nil`;
  - `av_compile_noovf`, D6's `uv_compile_noovf` with adler's premises: `envRel_cap1 hb`, `loader_ok`, `hsrc` open. The compiled
    run starts from `[scaleLay b, Lb]`, and its result is VRel-related at `avTr = bits 64`.
- **`Brownfield/S2B/TransferAv.lean`** (`Brownfield.S2BS`), 54 lines: `av_lowerT_link`, `av_frag_typed`, `av_frag_eAv'` and
  `av_value_typed`. The last is D6's `uv_value_typed` proof over `AV.adler_cv_value`. Every returning ⟶₂ run of the typed instance
  (at `len : Nat`) returns `bits 64` of `adlerVal (BitVec.ofInt 64 adler).toNat f b len`, and the region is unchanged.
- **`attempts/StaticsAvMutL.lean`**: StaticsAv with `av_link`'s cap list at `.cap (b + 1)`, one line (:54).

**Measured before this pin** (the generator's dry run, to scratch; no Lean was run for this stage):
- The counts are derived, not typed. A scratch pass over the templates found three of my typed counts wrong (uvBody 4 → 5,
  Γu 3 → 4, `uv_` 15 → 11). It also found that the generic `(eTyU size k)` rename ate the `uv_link` block (3 hits where 2 were
  meant). The block now runs first, and the derived counts are in the tool.
- **Names:** `envRel_cap1` is declared nowhere else under Brownfield/. `Table` and `W` are VIRC's (compiler/VIRC/Word.lean), open
  in both EnvCv and EnvAv.
- **G is one-cap ready:** `S3.B.G.compile_x86_noovf` (X86Gen.lean:17) is generic in Γ₀, `vs` and `ρw₀`, so stage 4 needs no new
  composition.

## Predictions
| id | prediction |
|---|---|
| AS1 | `av_ok2` is green by D6's `show ((inRange adler && true) && ((inRange len && true) && Tm.ok2 avBody)) = true`. `ctlA_ok2_big` is `false` by `rfl`. |
| AS2 | `av_hT`, `av_good`, `av_hlen` and `av_link` are green. **`av_link` holds by `rfl` with the one cap [cap b]**, which is `eAv'`'s substitution (stage 0b). |
| AS3 | `av_value_typed` is green on the three axioms, from `AV.adler_cv_value`, with NO new ⟶₂ lemma and D6's proof text after names. Its hypotheses are adler_cv_value's (hlen, hL, hb0) plus the frame (σ, σf, hP, hd, hwf). The `len : Nat` → `Int` casts the instance needs are inserted by elaboration, not written. |
| AS4 | **EnvAv:** `envRel_cap1` is green within envRel_cap2's own axioms, [propext, Classical.choice, Quot.sound] (EnvCv.lean:41 as printed). `av_compile_noovf` is green on the three axioms, as `uv_compile_noovf` with adler's premises. **No premise of S2B's theorem is specific to the cap count** besides `EnvRel`, which `envRel_cap1` meets. |
| AS5 | **The pinned red** (attempts/StaticsAvMutL.lean, audit mode, one line): `av_link` at cap `b + 1` gives **TWO errors, both on `av_link`**: the declaration-level check and the term's mismatch (the failed `:= rfl` rule). 0 errors elsewhere. |
| AS6 | **Budget:** StaticsAv ≤ 70 lines, EnvAv ≤ 50, TransferAv ≤ 70 (dry run: 63, 38, 54). ≤ 3 builds at P2 on committed sources: ONE build of targets `Brownfield.S2B.EnvAv` and `Brownfield.S2B.TransferAv` together, then the red. `maxRecDepth 200000` is carried on each `rfl` over the term. 0 edits to any existing file: `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files. |

## What would show this file wrong
- a static premise that fails for adler and held for D6 (a one-cap shape S2B checks and the two-cap programs never reached);
- a new ⟶₂ lemma;
- any axiom beyond the three;
- `av_link` needing anything other than [cap b];
- a hand edit to a generated file;
- this file edited after StaticsAv exists.
