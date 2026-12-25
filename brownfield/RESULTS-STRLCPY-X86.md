# RESULTS — STATUS-vir row 585, stage 4: strlcpy's compiled run and its x86 run (PREDICTIONS-STRLCPY-X86, pinned 74d2028)

Scored by the 130th vir head on local branch `brownfield-layer`. The order:
1. InstSv and X86Sv drafted (uncommitted) while stage 3 queued;
2. the pin written after the drafts and committed after stage 3 was green (74d2028);
3. the drafts committed before any build (dd32ed9);
4. bf-269 green, with SX5's red writer and mutant committed before the red ran (10c58d6);
5. bf-270, the red.

**`Brownfield.S2BX.strlcpy_x86` is PROVED** (bf-269: `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders, no `sorry`;
InstSv 1.0 s, X86Sv 1.2 s), on `[propext, Classical.choice, Quot.sound]`.
- **What it says:** OpenBSD strlcpy's C, translated by T, typed under TypingB and compiled by VIR's S1, S2 and S3 over the THIN B
  chain, reaches x86. Every terminating source run of the typed instance is matched, at some x86 step count, by an x86 state
  R3-related to a word run that ends `done` with a result VRel-related to `ofInt 64 L` (src's string length). Otherwise it takes
  S3's resource exit.
- **What it assumes:** the x86-layout hypotheses are parameters, as in compile_x86_proved.
- **The other two:** `strlcpy_cv_compiled` and `sv_noFaultP` are on the same three axioms.
- This is the second program through the x86 edge after crc32_z, and the first that STORES.

## Scored
| id | measured | verdict |
|---|---|---|
| SX1 | `strlcpy_cv_compiled` is green on the three axioms. Its hypotheses are as pinned: hds, L's four facts, `inRange dsize`, the frame, and the loader's WF, Placed, CellsInR and two lookups. **No `Ls < 2^63` is taken**: `Placed` gives Ls ≤ 2⁶⁰ and Ld ≤ 2⁶⁰, and dsize ≤ 2⁶⁰ follows by `ofInt_le`. | **HOLDS** |
| SX2 | `sv_noFaultP` is green from the SAFETY triple (`strlcpy_cv_safe`, hnul only), with cv_noFaultP's proof text under strlcpy's names. | **HOLDS** |
| SX3 | `strlcpy_x86` is green on the three axioms. **No lemma of S3 or of the thin chain is new:** `git diff --name-only 74d2028..HEAD` outside logs/attempts/tools lists InstSv.lean and X86Sv.lean only. Across the whole row (af277b3..HEAD), 0 pre-existing files are modified. The statement's identity with compile_x86_proved's instance is READ, as RESULTS-S2B-COMPOSE's C3 was: crc32_x86's composition with strlcpy's names, and the escape branch unchanged. Row 583's machine check (SURVEY-STMT-ID) is not built yet. | **HOLDS** (identity by reading) |
| SX4 | InstSv **39** ≤ 45, X86Sv **87** ≤ 95; **1 build** ≤ 3, `ticket P2`, on committed sources. | **HOLDS** |
| SX5 | attempts/X86SvMutE.lean (one line, :70: `envRel_cap2 hdR hsR` in h0), bf-270 `saltbuild EXIT=1`. **TWO errors:** (1) :70:37, "Application type mismatch: hdR has type `lookup d … = some Ld` but is expected to have type `lookup s … = some ?m`", which is the pinned site. (2) :64:96, "unsolved goals" at strlcpy_x86's `:= by`. | **site HOLDS; count FALSE** (2, pinned 1) |

## What happened
- **SX5's count:** the pin reasoned "h0 keeps its stated type". But `have h0 := …` has NO stated type, so the failed elaboration
  aborts the tactic block, and the enclosing `by` reports its goal unsolved. This is the same family as RESULTS-STRLCPY-CV's rule (a
  failed `:= rfl` reports twice). A pinned single-error red must name a declaration whose failure cannot abort an enclosing block.
- **bf-270 was not registered:** it ran with no queue and ended before the registration call. The registry correctly refused the
  empty pid that call computed.

## Limits
- Partial correctness (a run that terminates), as crc32_x86.
- The layout hypotheses are parameters; a concrete layout for strlcpy (as X86Concrete for u32_add) is not built.
- The statement identity in SX3 is by reading, until row 583's tool exists.

## Addendum (2026-12-02, the 132nd vir head): SX3 scored by machine
strlcpy_x86's statement identity, read by eye here, is now checked by `#stmt_id` (row 583 step 2, RESULTS-STMT-ID). Brownfield/S2B/StmtIdChecks.lean:16 logs `IDENTICAL (the allowance fired 1 time(s))` against G (`S3.B.G.compile_x86_noovf`) at bf-300 and bf-302. The comparison is on elaborated `Expr`s, syntactic after unification, with ONE allowance: VRel's value argument, the program's value for G's bound `w`. No verdict here moves.
