# PREDICTIONS — STATUS-vir row 588, stage 1: a TypingB derivation for adler32_z's cap-var term

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`. It is pinned BEFORE the instance file below exists and
before any build for it. Row 586 stage 1 (RESULTS-SUDO-D6-TYPED) reused TypedS's generic, store-capable checker unchanged and
added one instance file; this stage does the same for adler.

## The object
- **`Brownfield/S2B/TypedAv.lean`** (namespace `Brownfield.S2BS`, beside TypedSv and TypedUv; all its names are new). It is
  TypedUv's instance section, re-aimed at `AV.eAv adler len`:
  - `Γa := [tcap]` (Γ₀ = [CAP_buf], ONE cap; D6 and strlcpy had two);
  - `avArg`, the fix's argument tuple, read from the term under its TWO `ofInt .w64` binds (adler, len), as D6's;
  - `avTa := (inferA (bits64 :: bits64 :: Γa) avArg).getD tunit`;
  - `avTr := .base (.bits .w64)`: adler RETURNS `bits 64` (block 30 is `ret` of the retval slot), as strlcpy and crc32 did;
  - `eTyA adler len := retypeT (avTa, avTr) Γa (AV.eAv adler len)`.
- TypedS, TypedCv and every other existing file are untouched. **tools/mk_typed_av.py** (committed with this pin) writes the file
  from TypedUv.lean by 36 COUNTED replacements, never retyped: each must occur exactly its stated count when applied, or the tool
  refuses and writes nothing. A residue check refuses any of D6's names or prose left over (`D6` itself is allowed once, in control
  (b)'s docstring).

**Measured before this pin.** No Lean was run for this stage.
- **The generator's dry run** (to scratch): 72 lines, 3,246 B; `diff` against TypedUv.lean shows 77 changed lines. Its own counts
  caught two of my defects before any write. One count was typed wrong (uvTr 6, really 5). The `#print axioms` lines hold QUALIFIED
  names, which a word-bounded rename never matches. The counts are now the ones a scratch pass over TypedUv derived. The new names
  (Γa, avArg, avTa, avTr, eTyA, lift_tyA, av_typedB, ctlA_untyped, ctlA_pair, ctlA_nostore, ownA_untracked, av_wfB, av_fnOk) are
  declared nowhere else under Brownfield/; the same scan finds Γu and uvArg in TypedUv.lean.
- **Control (c)'s premise, read at the objects:** TypedS's `checkT` (TypedS.lean:48–58) and TypedCv's (TypedCv.lean:81–88) differ
  in ONE clause, `.letOp .store` (TypedS.lean:55–57). TypedS is tools/mk_typed_s.py's copy of TypedCv plus that clause.
- **The term:** stage 0a's census (PREDICTIONS-ADLER-CV0) counts 210 letOp (175 `.m`, 35 load, 0 store) and 35 inserted letE, each
  binding buf's cap projected from the state. So every load's cap is a fresh owned variable, TypedS's `loadOk` shape. The term is
  45,607 B, 1.35× D6's; TypedUv built in 2.6 s at bf-275.

## Predictions
| id | prediction |
|---|---|
| TA1 | **The typed lift lands on T's term:** `lowerT (eTyA adler len) = tl_adler_cv adler len` by `rfl`, for every adler and len. |
| TA2 | **No new checker:** TypedS is reused UNCHANGED (0 lines edited in TypedS or TypedCv). |
| TA3 | **The derivation:** `HasTypeB Γa [true] (eTyA adler len) avTr`, for every adler and len, by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most. The kernel evaluation passes all 35 loads and the `bits 64` return. |
| TA4 | **The controls:** (a) the checker on the `tunit`-annotated `AV.eAv 0 0` is `false` by `rfl`; (b) the checker on `eTyA 0 0` at D6's `prod tbool tint` is `false` by `rfl`, so the result type is constrained. **(c) is the OPPOSITE of D6's and strlcpy's: crc32's checker (`S2BT.checkT`) on `eTyA 0 0` at `avTr` is `true` by `rfl`**, because adler has no store, so the store clause is NOT load-bearing here. |
| TA5 | **Ownership is still untracked through the tuple:** the checker on `eTyA 0 0` with Δ₀ = `[false]` is `true`. |
| TA6 | **C2's statics on the typed term:** `Tm.wfB 1 (eTyA adler len) = true` and `Tm.fnOk (eTyA adler len) = true`, by `rfl`. |
| TA7 | **The instance is TypedUv's.** `diff` against TypedUv.lean differs only in names, the import, `Γa` (one tcap), `avTr`, the masks (`[true]`, `[false]`), `wfB`'s count, control (b)'s type, control (c)'s expected value, and docstrings. |
| TA8 | **Budget:** TypedAv ≤ 90 lines; ≤ 2 builds at P2 on committed sources (≤ 4 counting my own reds); every `maxRecDepth` carried from TypedUv and stated; the module builds in under 60 s. |

## What would show this file wrong
- a load the checker refuses (TA3 red at a load);
- `avArg` not found under two letOps (`avTa` would fall back to `tunit`, so TA3 is red);
- control (b) TRUE: the result type would then not be checked;
- control (c) FALSE: crc32's checker would be refusing something other than a store, i.e. the two checkers differ in more than the
  store clause;
- this file edited after TypedAv.lean exists.
