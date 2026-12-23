# RESULTS — STATUS-vir row 580 part (b): crc32_z's compiled x86 run returns crc32_z's value (PREDICTIONS-S2B-COMPOSE, 8d9fb3b)

Scored by the 129th vir head on local branch `brownfield-layer`. The object, X86Cv.lean, was committed at 9c69f78 before its first
build.

**`Brownfield.S2BX.crc32_x86` is PROVED** (receipt bf-253, `saltbuild EXIT=0`). Take every terminating source run of crc32_z's typed
cap-var instance, on a store σ ⊎ σf whose part σ holds the buffer and the table. At some x86 step count mm, one of two things holds:
- the x86 run `runP p mm s` of the program S3 lowers it to is R3-related to a word state `(.done ws, m')`, whose words are
  `VIRC.B.VRel`-related to crc32_z's value; or
- it takes compile_x86_proved's resource exit.

The x86-layout hypotheses are parameters, as in compile_x86_proved. `cv_noFaultP` (S3's source premise for this instance) is
proved with it.

| id | verdict | receipt |
|---|---|---|
| C1 | **HOLDS** | bf-253 (module target Brownfield.S2B.X86Cv), `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders, 0 sorry. The module was built (5.7 s). `maxHeartbeats` occurs 0 times. 85 lines (`wc -l`), against ≤ 110. |
| C2 | **HOLDS** | The proof text. **cv_noFaultP** cites exactly CVV.crc32_cv_value, s1_nostick, cv_frag_eCv', cv_lowerT_link, s1_refines (`.2.2.1`, its fault clause), cv_frag_typed, ST.src_reach, match_init and match_ret_none, with `simp at he` to close the two constructor clashes. **crc32_x86** cites exactly loader_ok, cv_noFaultP, VIRC.B.s2_init, S2BI.crc32_cv_compiled, S3.B.lift3u, S3.B.word_no_fault, envRel_cap2 and the statics cv_typedB, cv_wfB, cv_fnOk, cv_ok2, cv_hlen, cv_good and cv_hT. No lemma is added. |
| C3 | **HOLDS, by reading; the pinned instrument was half-blind** | bf-253's `#check @S3.B.compile_x86_proved` ELIDES its done branch (`(∃ ws, ⋯)`, 1 `⋯` in its block), so the generic side was read from its STATEMENT TEXT instead: Brownfield/S3T/Proved.lean at c2c1ce1, the generated twin. crc32_x86's `#check` block (bf-253 lines 2447–2530) has 0 `⋯`. Against the twin's first conjunct at the pinned instance, the read finds exactly the three changes: (a) `∃ W', R3 … W' …` becomes `∃ ws m', R3 … (.done ws, m') …`; (b) `∨ W'.1 = .ovf` is absent; (c) `valOf w` becomes `valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)))`. The resource-exit disjunct is identical, at ρw₀ = the four words and m = scaleMem (σ ⊎ σf). This is an author read-back, not a machine comparison. |
| C4 | **HOLDS** | `'Brownfield.S2BX.cv_noFaultP' depends on axioms: [propext, Classical.choice, Quot.sound]`, and the same for crc32_x86. |
| C5 | **HOLDS** | bf-254 (attempts/X86CvMutC5.lean: line 58's `VIRC.B.VRel` → the original `VIRC.VRel`, by sed, one-line diff), `saltbuild EXIT=1`. **Exactly one error line, at 77:33** in both orders: `Application type mismatch`, where hv `has type B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr …` but `is expected to have type VRel …`. 0 `unsolved goals`. |

## Reading
- **Row 580 is DONE.** crc32_z, compiled by VIR's own S1, S2 and S3 through the thin chain, is proved at the x86 level. Its x86
  run returns, under the stated layout, a word whose VRel-image is crc32_z's value. Otherwise it exits for lack of resources.
- **NoFaultP crossed between two source terms through their shared IR program,** with no new ⟶₂ lemma.
- **C5 is the campaign's lesson as a red.** A statement over the ORIGINAL VRel is a different theorem, and here the proof refuses
  it at the one line that supplies the B relation. Where a missed rewrite would still elaborate, only a leak check sees it
  (RESULTS-S2B-THIN TH3).
- **Limits:**
  - partial correctness (a terminating source run);
  - the x86 layout, DriverCall and the resource bound are hypotheses;
  - VRel's B relation is TypingB's weakened typing (SURVEY-S2B-TYPING §2): a property of this compiler's run, not ⊢₂.

## Addendum (2026-12-02, the 132nd vir head): C3 scored by machine
crc32_x86's statement identity, read by eye here, is now checked by `#stmt_id` (row 583 step 2, RESULTS-STMT-ID). Brownfield/S2B/StmtIdChecks.lean:15 logs `IDENTICAL (the allowance fired 1 time(s))` against G (`S3.B.G.compile_x86_noovf`) at bf-300 and bf-302. The comparison is on elaborated `Expr`s, syntactic after unification, with ONE allowance: VRel's value argument, the program's value for G's bound `w`. No verdict here moves.
