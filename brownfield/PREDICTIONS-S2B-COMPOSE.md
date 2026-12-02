# PREDICTIONS — STATUS-vir row 580, part (b): crc32_z's compiled x86 run returns crc32_z's value

Pinned 2026-12-02 by the 129th vir head on local branch `brownfield-layer`, BEFORE any Lean for this part. Rows 578, 579 and 580(a)
are green (RESULTS-S2B-THIN, -X86, -REPOINT): stage 4's crc32_cv_compiled and S3.B.compile_x86_proved are in ONE environment.

## The object (committed before its first build)
**`Brownfield/S2B/X86Cv.lean`** (namespace Brownfield.S2BX), importing InstCv, S3T.Proved and NoStick. Two theorems:

1. **`cv_noFaultP`**: `S3.NoFaultP [cap g, cap b] (eTy crc len) (σ ⊎ σf)`, under crc32_cv_value's hypotheses (hlen, hinit, the
   regions, Disj, WF). crc32's green triple is over `eCv'`, a different source term with the SAME IR program (`cv_lowerT_link`,
   by rfl). So:
   - **no fault:** a fault of the typed instance gives, by s1_refines' fault clause, an IR run stuck at a `.run` state. s1_nostick
     on eCv' (fed by the triple's safety and post) says every stuck state of that IR program is `.done`. Contradiction.
   - **returns evaluate:** a `ret a` with `eval a = none` gives, by src_reach + match_init + match_ret_none, an IR run stuck at a
     `.run` state. The same contradiction follows.
2. **`crc32_x86`**: for every terminating source run of the typed instance, ∃ mm, EITHER the x86 run (runP p mm s) is R3-related
   to a word state `(.done ws, m')` with `VIRC.B.VRel … (valOf crc32Val) ws`, OR a resource exit (ResWhy/ResExit), exactly
   compile_x86_proved's escape.
   - The proof mirrors compile_x86_proved's own: VIRC.B.s2_init + S3.B.lift3u + S3.B.word_no_fault (hP = cv_noFaultP). Its word
     run is crc32_cv_compiled's, which already ends `.done`, so there is NO `ovf` branch to exclude.
   - The x86-layout hypotheses (ilen, hbytes, hNm, hNt, hL, hcanon, hretc, hstub, DriverCall, hrip, hlive) are PARAMETERS, as in
     compile_x86_proved.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| C1 | X86Cv.lean is GREEN within ≤ 3 builds: `saltbuild EXIT=0`, 0 errors in both orders, 0 sorry, NO maxHeartbeats option. It is ≤ 110 lines (`wc -l`). | EXIT; errors both orders; `wc -l`; grep |
| C2 | **No new semantics.** cv_noFaultP cites only CVV.crc32_cv_value, s1_nostick, cv_frag_eCv', cv_lowerT_link, s1_refines, cv_frag_typed, ST.src_reach, match_init and match_ret_none. crc32_x86 cites only loader_ok, cv_noFaultP, VIRC.B.s2_init, S2BI.crc32_cv_compiled, S3.B.lift3u, S3.B.word_no_fault, envRel_cap2 and the statics (cv_typedB, cv_wfB, cv_fnOk, cv_ok2, cv_hlen, cv_good, cv_hT). No lemma about crc32's ⟶₂ steps, the word machine or x86 is added. | the proof text |
| C3 | **Statement identity.** crc32_x86's conclusion is S3.B.compile_x86_proved's FIRST conjunct at Γ₀ = Γc, Δ₀ = [true, true], e = eTy crc len, τ = cvTr, vs = [cap g, cap b], ρw₀ = the four words, lay = scaleLay, σ := σ ⊎ σf, m := scaleMem (σ ⊎ σf), with exactly three changes: (a) W' is `(.done ws, m')`; (b) the `∨ W'.1 = .ovf` disjunct is absent; (c) `valOf w` is crc32_z's value. It is read off the `#check` of both in the same build. | the `#check` lines |
| C4 | The axioms of cv_noFaultP and crc32_x86 are within `[propext, Classical.choice, Quot.sound]`. | axioms lines |
| C5 | **A red, pinned after C1's green and before its run:** the exact lines of a mutant (computed from the green file at that pin). | its own pin, in this file |

## C5 — the mutant, PINNED here after bf-253's green (C1) and BEFORE its run
**The missed-rewrite mutant:** `attempts/X86CvMutC5.lean` is X86Cv.lean at 9c69f78 with exactly ONE change, made by script (`sed`
on line 58 only, `diff` of one line). crc32_x86's statement names the ORIGINAL `VIRC.VRel` where the green file names
`VIRC.B.VRel` (line 58, its only occurrence). The mutated statement is well typed, because the original has the same signature.
**Predicted:**
- `saltbuild EXIT=1`, with **exactly ONE error line, at line 77** (`· exact ⟨mm, .inl ⟨ws, m', hR, hv⟩⟩`): a type mismatch at `hv`,
  which is a `VIRC.B.VRel` where the mutated goal asks for `VIRC.VRel`.
- No error at line 58, in cv_noFaultP, or anywhere else, in both orders.
- **If** an `unsolved goals` line also appears (at crc32_x86's `by` or at the bullet), as at SI4 (RESULTS-S2B-INST), C5 is FALSE
  as pinned, and the extra line is recorded.

## What would show this wrong
- **C2 needs a lemma:** the two halves of NoFaultP do not transfer between the two source terms through their shared IR program.
  The count of new lemmas is the rate.
- **C3 differs beyond (a)–(c):** the instance is not the theorem it claims to be.
