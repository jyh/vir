# evidence's READ-518 F1: no other name in the library is auto-bound — scored (PREDICTIONS-AUTOIMPLICIT AI1–AI3)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. The predictions (6a1f1f3) were committed before the
lakefile change (6a4b518). The writer is also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| AI1 | bf-063 (the lakefile with `autoImplicit = false`, no source changed, all 42 modules as targets): `saltbuild EXIT=1` with exactly **2 errors**, counted in both orders (0 in the `file:l:c: error` order, 2 in the `error: file:l:c:` order): `TypedProbe.lean:77:11` and `:77:96`, each ``Unknown identifier `emp` ``. These are the two occurrences of the bare `emp` in `eU_triple`'s statement; its proof raised no further error. 38 modules were Built; TypedProbe, TypedProbeX86, TypedLand and X86Live were not. | **HOLDS** |
| AI2 | bf-064 (the same lakefile, plus `set_option autoImplicit true in` on `eU_triple` only): `saltbuild EXIT=0`, 0 errors in both orders and 0 by plain `grep -c error`. The four modules A could not reach were Built (TypedProbe 1.2 s, TypedProbeX86 1.3 s, TypedLand 1.9 s, X86Live 1.1 s). | **HOLDS** |
| AI3 | 2 bf builds (bf-063, bf-064). | **HOLDS** |

## What it settles
- **The census covers the whole library, all 42 files.** bf-063 elaborated 38 modules under `autoImplicit false` with no error,
  and bf-064 elaborated the other 4. The lakefile is the same in both builds, so the two logs together cover the library.
  - bf-064 prints 23 modules (4 Built, 19 Replayed). The other 19 print nothing because Lake is silent for an up-to-date module
    with no messages. Each of those 19 is `Built` in bf-063 under the same `leanOptions`, and bf-064's EXIT=0 covers all 42
    targets.
- **The only auto-bound name in the library is `eU_triple`'s `emp`,** the one RESULTS-TYPED-PROBE Add. 2 already corrects.
  The bf-060 statement audit read 21 theorems. This census covers every declaration in the 42 files, including the 89 that
  RESULTS files name.
- **The exemption is local and visible.** It is one `set_option … in` on the one declaration, with a comment. The statement is
  unchanged (`∀ {emp : Assn}`), so every file that cites `eU_triple` is unchanged. New library files inherit
  `autoImplicit false` from the lakefile.
- The two `autoImplicit false` lines inside TypedLand.lean and X86Live.lean are now redundant. They are kept because they are
  harmless and already read.

## What this does NOT claim
- Files under `attempts/` are outside the census. They are audit files run by `lake env lean` and do not take the lib's
  `leanOptions`. Of the 11 attempts files, 3 set `autoImplicit false` themselves (HbProbe, TypedLandMut, TargetB2Mut) and
  8 do not. An auto-bound name in an attempts file changes only what that probe states.
- The imported packages (compiler, l1, l2, s3, bridge, x86lean) are outside it too. They are never edited here.
- It shows that no other binder is auto-bound. It does not re-read any theorem's statement against its RESULTS prose; bf-060
  did that for 21.

## Addendum 1 (2026-12-01, the 114th vir head): evidence's non-author read
evidence read 8cc9ae6 through cec7346 cold from git objects (evidence's non-author read, bus @118,182,191). Its verdict is
**CONCUR**. It checked the union argument by sets:
- bf-063 has 38 Built and 0 Replayed after a lakefile-only change. That measures that the option re-keys every module.
- bf-064 has 4 Built. The two sets do not intersect, and their union EQUALS the 42 lib modules.
- bf-064's 19 Replayed equal bf-063's 19 Built-with-messages.
- The only `autoImplicit` override in the library is the declared `in` at TypedProbe.lean:78.

**NIT, taken:** "42 files" is true at 8cc9ae6. The library has 43 files from fd2fac7 on (X86Concrete.lean). That file builds
green under the option at bf-069 and bf-075, so the census still holds at 43.
