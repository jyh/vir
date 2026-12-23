# RESULTS — STATUS-vir row 588 stage 1: a TypingB derivation for adler32_z's cap-var term (PREDICTIONS-ADLER-TYPED)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is f63a6dd. TypedAv.lean was written by
tools/mk_typed_av.py and committed at 73c86ca, before its first build.

**adler's cap-var term has a TypingB derivation:** `Brownfield.S2BS.av_typedB : HasTypeB [tcap] [true] (eTyA adler len) (bits 64)`
for every adler and len, by TypedS's checker unchanged, on [propext].

| id | verdict | receipt |
|---|---|---|
| TA1 | **HOLDS** | `lift_tyA : lowerT (eTyA adler len) = tl_adler_cv adler len` by `rfl` (bf-290), on [propext]. |
| TA2 | **HOLDS** | `git diff --name-only --diff-filter=MDR f63a6dd..HEAD` lists 0 files; the stage adds one file (72 lines). TypedS and TypedCv are untouched. |
| TA3 | **HOLDS** | `av_typedB` by `checkT_sound _ _ _ _ (by rfl)` on **[propext]**: the kernel evaluation passed all 35 loads and the `bits 64` return. |
| TA4 | **HOLDS** | (a) `ctlA_untyped` (the `tunit`-annotated `AV.eAv 0 0`) is `false` by `rfl`. (b) `ctlA_pair` (the result type `prod tbool tint`) is `false` by `rfl`. **(c) `ctlA_nostore`: crc32's checker on `eTyA 0 0` is `true` by `rfl`**, the opposite of D6's and strlcpy's (both `false`). The two checkers differ only in the store clause, and adler has no store. Each is on [propext]. The check is not vacuous: D6's ctlU_nostore shows the same checker returning `false` on a term with stores. |
| TA5 | **HOLDS** | `ownA_untracked`: the checker on `eTyA 0 0` with Δ₀ = `[false]` is `true`. TypingB still reads no ownership through the state tuple. |
| TA6 | **HOLDS** | `av_wfB : Tm.wfB 1 (eTyA adler len) = true` and `av_fnOk` by `rfl`, each on [propext]. |
| TA7 | **HOLDS** | `diff` against TypedUv.lean: 77 changed lines. Each is one of the pinned kinds (names, the import, Γa, avTr, the masks, wfB's count, control (b)'s type, control (c)'s expected value, docstrings); the generator's 36 counted replacements and its residue check are the receipt. |
| TA8 | **HOLDS** | 72 lines (≤ 90); **1 build** (bf-290, `ticket P2`, ≤ 2) on committed sources; each `maxRecDepth 200000` is TypedUv's; TypedAv built in 4.4 s (< 60 s). |

## What happened
- The instance is TypedUv's under 36 counted replacements. The generator's counts caught two of my defects in the dry run, before
  any write: one typed count (uvTr 6, really 5), and the `#print axioms` lines, whose qualified names a word-bounded rename never
  matches. The counts in the committed tool were derived by a scratch pass over TypedUv, not typed.
- adler is the first program of the four on the x86 edge with NO store. Its term is typed by crc32's checker as well as by TypedS's.
  The store clause that strlcpy's stage 1 added is not exercised here.

## Next (stage 2)
StaticsAv, EnvAv and TransferAv, in row 586's shape (crc32's two binds, ONE cap, a `bits 64` result). Pinned first.
