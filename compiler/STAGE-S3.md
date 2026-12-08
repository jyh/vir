# STAGE-S3: the compiler's x86 stage (word code → x86lean `Program` over `stepP`), readings

**Written 2026-11-15 by the 79th vir head.** The source record for RESULTS-12's S3 cells (amend-23 §K). Every reading names the
artifact it was read from and how, so it can be re-read without asking. The declarations are compiler/DECLARATIONS-S3.md (main
text + Addenda 1–15, each written before its file); the project is s3/ (lib S3; x86lean by git at paris/c3-effects 4f08f91;
compiler and bridge by path).
**The fixed-width layer at S3** (row 507, Addenda 17–30) is summarised in one place in the last section, "SUMMARY: the fixed-width
layer at S3".

## The theorems
- **`S3.s3_refines_from_s2`** (s3/S3/Sem3.lean): for `lower3 ilen tbl main base`, every word run of S2's machine from main's
  start is matched by an x86lean `stepP` run reaching R3 at its end in ≥ n + 3 steps, or returning RES at a reached word state
  whose `ResWhy` holds (ENV or STACK outgrown). Premises: the layout (`L.Ok`, canonical addresses, the stub's return point),
  `DriverCall`, Fragment3's static clauses (1 ≤ ilen; code < 2⁶⁴ bytes; table < 2⁶⁴ entries; `needW` of main and every body ≤
  |BUF|), S2's `SRel` at the start, L.live ⊇ the start store's live cells.
- **`S3.compile_x86`** (s3/S3/Cross3.lean, Addendum 15): S1 ∘ S2 ∘ S3 about the SOURCE program `instL 0 vs e`: (1) a run that
  finishes with `ret a` ends, after mm machine steps, R3-related to `done ws` with ws related to a's value (returned stDone, r13 =
  |ws|, the words at BUF) or to OVF; (2) a run that faults ends R3-related to FAULT or OVF; (3) n source steps are matched by mm ≥ n
  machine steps or a stop at OVF; in every clause RES (with `ResWhy`) is the other exit. No premise beyond the union of the stages'.

## Readings against amend-23 §K
- **K2 for S3: HOLDS.** `s3_refines_from_s2` and `compile_x86` quantify over `tbl`, `main` (resp. `e`); no statement is about one
  output. With S1 and S2 (STAGE-S1, STAGE-S2), each stage is one ∀-program theorem.
- **K4: FALSIFIED.** Population: the instruction constructors in S3's code generator, s3/S3/Lower3.lean (the only file defining
  `gen`, `arithCode`, `evalTo`, `envRoom`, `prependBuf`, `stackRoom`, `prependLoop`, `dispatch*`, `exitCode`, `entryStub`,
  `lower3`). Method: every constructor of x86lean's `Op` (X86/Syntax.lean:1526 at 4f08f91, 110 constructors, the list derived
  from the file) counted in Lower3.lean, then `.bin` kinds separately. Emitted: mov, lea, add, sub, and, or, cmp, test, jcc, jmp,
  call, ret (all §3), imul, setcc (declared at the pin), and **push, pop** (`entryStub` line 232 and `gen`'s `letE`, lines
  181/183: r12 saved across the call) and **cmovle** (`arithCode` line 93, `max`). The three were declared in DECLARATIONS-S3's
  main text (the `max` and `letE` bullets) before the code, and are outside §3 ∪ {imul, setcc, jo}. The entry stub is in every
  lowered program, so push/pop is emitted for every program, not only for max or letE. All three are x86lean `Op`s that `stepP`
  executes, and each has a T-exact row in x86lean's docs/COVERAGE.md at 4f08f91 (`push` r q, `pop` r q, `cmovcc`; read by
  the row text, not re-run), so the finding is about the prediction's list, not about an unvalidated instruction.
- **K3: the tool reads FALSIFIED; the author reads HOLDS on the prediction's words; a NON-AUTHOR call is owed.** The driver theorem
  is `S3.driver_x86` (s3/S3/Driver3.lean, DECLARATIONS-DRIVER Addenda 4–5; s3-130 EXIT=0; audit s3-audit-018 86/86 within the
  three). `k5/tools/k3_check.py` over k7/logs/k7-probe-K3-003.log (derived whitelist VIRC · VIRL1 · VIRL2 · X86): **FALSIFIED**,
  100 constants, offending only `S3.*` (21 names: AtHead, CodeAt, Ctx3, Lay3 and its fields, allCode, bytes, ctxOf, loopCode,
  lower3, needW, rd, stubHead) and `VIRBridge.Live`. `S3.compile_x86` reads the same way (S3.* and VIRBridge.Live). The positive
  control `K7.router_x86` reads FALSIFIED with `VIRL3.F` and `K5.*` among its offenders, so the check separates a statement about
  the router from one that is not. **No constant of DEFLATE or the router** (VIRL3 · K5 · K7 · VIRDeflate) is in driver_x86's
  statement. amend-23 K3 says the constants are drawn from "the compiler's, L2's and x86lean's namespaces"; S3 (the compiler's x86
  stage, DECLARATIONS-S3) and VIRBridge (its word↔byte bridge, DECLARATIONS-S3-bridge) are the compiler's own, born after the
  whitelist was typed. Whether they count is a reading the author does not make about its own result after the fact: the precedent
  (driver_l2, row 307) MOVED definitions into VIRC rather than widen the list. The tool's verdict stands as the score until a
  non-author rules.
- **The driver's start-only form: `S3.driver_x86_R`** (s3/S3/SrcR.lean, DECLARATIONS-DRIVER Addendum 6; s3-132 EXIT=0, first
  build; audit s3-audit-019 90/90 within the three) takes L.live ⊇ Live σ lay at the START store only. It carries σ.R through S2
  (`s2_run_R`: each IR step keeps σ.R by `stepIR_R` with NoAF from that step's SRel; `compile_refines_mem_R`) and the live set by
  `live_of_R`. Addendum 5's per-reached-store premise is no longer needed; `driver_x86` stays as proved beside it. Its statement's
  constants are driver_x86's (the same K3 reading applies).
- **K7: HOLDS on its declared rule (DECLARATIONS-K7 Addendum 3), limits stated; non-author read owed.** *(Superseded 2026-11-15: RESULTS-12 Addendum 6, both conjuncts.)* K7-b1 `router_x86` carries
  compile_x86 to the router; K7-b2 `five_exits` (k7/K7/RouterExits.lean; audit k7-audit-006) witnesses all five of A.4's inputs at
  the x86 machine (DONE, CODE 1 · 2 · 2 · 2 · 0), with only evaluation facts about F and world-builder lemmas. Limits (k7/STAGE-K7.md):
  OVF excluded only at the five witnesses; the instantiation-vs-router-lemma reading is the author's.

## Runs
s3/logs through s3-118 and s3-audit-016: 136 logs (118 builds `s3-NNN`, 18 audits and controls), 136 `saltbuild EXIT=` lines
(73 EXIT=0, 63 EXIT=1), counted by `cat s3/logs/*.log | grep -h 'saltbuild EXIT=' | sort | uniq -c`. The plan's S3 guess was ~60
builds (OBJECT-COMPILER §4); no amend-23 row predicts S3's build count. `compile_x86`: s3-117 EXIT=0 (s3-116 red: `Op` ambiguous
between X86 and VIRL2); audit s3-audit-016 78/78 within propext · Classical.choice · Quot.sound (`axiom_gate.py --no-control`
rc 0; positive control s3-audit-control-002 sorryAx, rc 0; s3-audit-015 red: the root olean predated the import, rebuilt s3-118).

## ADDENDUM (2026-11-15, the 80th head): `drv_iter_N`, one driver iteration with OVF excluded (DECLARATIONS-DRIVER Addendum 8)
- **`S3.drv_iter_N` (s3/S3/DriverN.lean, a new file; no existing S3 file edited, the root S3.lean does not import it):**
  `drv_iter_R` plus SrcInRange of the iteration's source run. The machine reaches the head again (related at σ₁, σ₁.R = σ.R), or it
  leaves the loop at X with cb = stRes. The OVF branch is closed by `compile_noovf`. It names no program.
- **Builds:** s3-138 (S3.DriverN) EXIT=0. Audit: k7-audit-010 (k7 imports it), within propext · Classical.choice · Quot.sound.
  **Going red, and how weak it is:** s3-probe-mut-drvN-001, the same proof with the premise dropped, EXIT=1 at the OVF branch's
  `compile_noovf` call (`Unknown identifier hsrc`). That shows the premise is used there and nowhere else. It does NOT show that no
  other proof could close the branch without it.

## The fixed-width layer at S3, STAGED (OBJECT-MODINT §5; DECLARATIONS-S3 Addendum 17 and 17a; row 507, the 107th head)
- **Code generation is real and complete for every class:** `gen C pc (.mop q os k)` emits Addendum 17's sequence (`mopPre`:
  `evalArgs`, `mopCode`, and `.load`'s push of rdx). All 64-bit forms, the and-mask and shl/sar re-normalisations, and the §3
  guards to FAULT (the INT_MIN / −1 test is branch-free).
- **The static facts cover it:** `bytes_gen`, `gen_er` (with `evalArgs_er`, `mopCode_er`), `gen_ne_nil`, ReadOnly's `sf_step`,
  `needW`, `grow`, ResFree's `rW`, `envM`, `frD`, `envM_mono` and `top_step`.
- **The simulation is NOT yet claimed for any class.** `s3ok` is false everywhere. An unaccepted class demands 2⁶¹ BUF words,
  which `Lay3.Ok.buf_nowrap` excludes. So `sim_step`'s `mop` case is that contradiction, and `mop_refused` (Need3) states the
  refusal. No root's statement text changed.
- **Builds:** `ml-018` (the measurement: s3 red on the missing cases), `ml-019`, `ml-020` and `ml-021` red (`gen_ne_nil` needed
  `mopPre`; `sim_step` had no `mop` case; a namespace slip), then `ml-022` and `ml-023` green. Audit `ml-audit-006`: 104 rows
  within propext · Classical.choice · Quot.sound. Its control fires, and `axiom_gate` reads the triple OK.
- **Next:** one class at a time. Prove its `sim_mop` case, make it `s3ok` in the same commit, and go red first on a mutant of its
  sequence. Start with `bin`/`un` (add, sub, and, or, xor, neg, not, and imul's low half), whose S3 lemmas exist for the int
  operators. Then `zext`/`trunc`/`ofInt`/`toIntU`, then the compares, the shifts, and the divisions with their guards.

## The first classes, `bin` and `un`, ACCEPTED (DECLARATIONS-S3 Addendum 18 and 18a; row 507, the 108th head)
- **The theorems** (s3/S3/SimMop.lean, a new module beside Sim3, which it imports and does not edit):
  - `sim_mop`: one word step of `mop q os c` is simulated for every class that meets `OpSim C p q`. The answer's word is
    prepended and c reached as R3, a §3 fault is R3 `fault`, an operand overflow is R3 `ovf`, and RES comes only with
    `EnvOver` for one word.
  - `opSim_bin` and `opSim_un`: add, sub, mul (imul's low half), and, or, xor, neg and not, at EVERY width, on ANY operand words.
    They rest on ModRep's general `zx_bin` and `zx_un`: S2 reads an operand at `bits w` by `setWidth w`, so nothing assumes a
    zero-extended operand here.
  - `push_tail` is `sim_load`'s push, stated once; `evalWL_catOf` makes the operand run `evalTo_run`'s.
  - `s3ok` is true for `bin` and `un` and false for every other class. `sim_step`'s `mop` case uses `sim_mop` via
    `opSim_of_s3ok`, and otherwise closes on the 2⁶¹ refusal. `mop_refused` is restated for `s3ok q = false`. No root's
    statement text changed (MI4).
- **One code change, declared in Addendum 18:** `evalArgs C t os` is `evalTo C t (catOf os)`. It emits the same instructions as
  Add. 17 when each operand is one word, and it is right for any shape S2's `evalWL` reads.
- **Mutant, red in two stages** (`mutants/Lower3-nozx.lean`: `zx w` dropped from the bin and un sequences):
  - Stage 1, `logs/ml-mutant-nozx.log`, EXIT=1: 4 errors, all in `opSim_bin` and `opSim_un`, as predicted. They sit at the
    proofs' code-shape and end-address steps, NOT at the rdx equation the prediction's parenthesis named (18a).
  - Stage 2, `mutants/SimMop-nozx-thm.lean` with the same Lower3 mutant, `logs/ml-mutant-nozx-thm.log`, EXIT=1: exactly the 2
    predicted errors, the rdx `rfl` in each class, on the false goals `binW o x y = encW …` and `unW o x = encW …`.
  - Both originals were restored from git's index (Lower3.lean sha256/16 `1bdf590b2f94408e` before and after). `ml-026`
    rebuilt the tree green.
- **Builds:** `ml-025` green at the first run, then `ml-026` green after the restore (with two lint fixes in SimMop), plus the
  two mutant runs. Audit `ml-audit-008`: 133 rows (115 + 18 new), every one within propext · Classical.choice · Quot.sound. Its
  control `ml-audit-control-008` fires (sorryAx; Lean.trustCompiler), and `axiom_gate` reads the triple OK at src
  `556163a3d30a5156`.
- **Next: the classes whose Add. 17 sequences are right ONLY on zero-extended words.** Those are `zext`, `toIntU`, `cmp`
  eq/ult/ule, the shift amount and `lshr`, `udiv`/`urem`, and `nuw`. S2's `decW` reads any word, so those need the
  representation invariant (a `bits w` operand word is `encW` of its value) as a premise. It belongs in `StepSem`, discharged
  from S2's `SRel` in `stepSem_of_srel` (Sem3), declared in its own addendum before the first of them. (This line first said
  "Addendum 19"; Addendum 19 went to `trunc` and `ofInt`, below.) `trunc`, `sext`, `ofInt` and `toIntS` (zx or sx after the
  load) are right on any word and need no premise.

## `trunc` and `ofInt` ACCEPTED (DECLARATIONS-S3 Addendum 19 and 19a; row 507, the 108th head)
- **One lemma for the one-operand classes:** `opSim_ld1`. A class whose code is `ld rdx s0` followed by a tail that maps rdx by
  f (`TailRun`) meets `OpSim` when every word S2 reads as its argument answers `encW r = f x`. `tailRun_zx` and `tailRun_nil`
  are the first two tails.
- **`opSim_trunc`** (`zx_trunc`) and **`opSim_ofInt`** (`zx_ofInt`, through `ofInt_setWidth64`: an integer read at n ≤ 64
  bits is its 64-bit reading cut to n): both on ANY operand word. `s3ok` is now true for `bin`, `un`, `trunc` and `ofInt`.
- **Mutant `Lower3-nozx2`** (`zx` dropped from both sequences), red in two stages, each predicted before its build:
  - Stage 1, `logs/ml-mutant-nozx2.log`, EXIT=1: exactly 2 errors, at the `tailRun_zx` argument of each class (`TailRun C p []
    ?f` expected). That is 19a's refined step. Add. 19's first wording (at the code-shape `rfl`) was wrong, because the `rfl`
    fills the implicit tail.
  - Stage 2, `mutants/SimMop-nozx2-thm.lean` with the same Lower3 mutant, `logs/ml-mutant-nozx2-thm.log`, EXIT=1: exactly 2
    errors, at the value equations. The goals are `encW (.bits lo ((x[hi])[lo])) = id x` and
    `encW (.bits w (ofInt w (toInt x))) = id x`, both false at width < 64.
  - Both originals were restored from git's index (Lower3 sha256/16 `91bb60ca07ea649c`, SimMop `987a95fca1cd249c`, equal
    before and after), and `ml-029` rebuilt green.
- **Builds:** `ml-027` red (one slip in `decWL_one`, a `rfl` where `hb` was owed), then `ml-028` and `ml-029` green, plus the
  two mutant runs. Audit `ml-audit-009`: 144 rows (133 + 11), each within propext · Classical.choice · Quot.sound. Its control
  fires, and `axiom_gate` reads the triple OK at src `55f147672b66e723`.

## `sext` and `toIntS` ACCEPTED (DECLARATIONS-S3 Addendum 20; row 507, the 108th head)
- **`sx`.** `sx_run`: the two shifts are x86lean's `step_shift_reg_nonzero` (`stepP_shl_imm`, `stepP_sar_imm`; `sx_count`:
  the masked count is 64 − w; `sar_q`: `sar` at q is `sshiftRight`). `sxW_eq`, proved bit by bit: `sxW n x =
  (x[n]).signExtend 64` for 0 < n ≤ 64.
- **`opSim_toIntS`** (`sx_toIntS`) and **`opSim_sext`** (`zx_sext`, through `ofInt_setWidth64`, since core's `signExtend` is
  `ofInt` of `toInt`): both on ANY operand word, through `opSim_ld1`. `sext`'s tail is a composition (`tailRun_append`).
- `s3ok` is now true for `bin`, `un`, `trunc`, `ofInt`, `sext` and `toIntS`.
- **Mutant `Lower3-nosx`** (`sx` dropped from both sequences; sext keeps its `zx hi`), red in two stages, both as predicted:
  - Stage 1, `logs/ml-mutant-nosx.log`, EXIT=1: exactly 2 errors, each at the class's tail argument. For `sext` the error is
    inside the composed tail, at its `sx` part (`TailRun C p [] ?f` expected).
  - Stage 2, `mutants/SimMop-nosx-thm.lean`, `logs/ml-mutant-nosx-thm.log`, EXIT=1: exactly 2 errors, at the value equations.
    The goals are `encW (.bits hi (x[lo].signExtend hi)) = zxW hi x` and `encW (.int (x[w]).toInt) = id x`.
  - Both originals were restored from git's index (Lower3 `c2a04f69cd6b8c7a`, SimMop `647796d38548361d`, equal before and
    after), and `ml-032` rebuilt green.
- **Builds:** `ml-030` red (a structure instance wrapped onto a new line, which the parser closed early; `sar_q`'s zero had the
  wrong form), then `ml-031` and `ml-032` green, plus the two mutant runs. Audit `ml-audit-010`: 158 rows (144 + 14), each within
  the three. Its control fires, and `axiom_gate` reads the triple OK at src `d6d83f34c61eb98f`.
- **Left for row 507's S3:** `zext`, `toIntU`, `cmp` (eq/ult/ule need the representation invariant; slt/sle use `sx` on any
  word), and `chk` (13 operators). Before the first premise class: the representation invariant's addendum (a `StepSem`
  conjunct, discharged in `stepSem_of_srel`).

## The representation invariant, and `zext` and `toIntU` ACCEPTED (DECLARATIONS-S3 Addendum 21; row 507, the 108th head)
- **`MopCanon q os ρ`** (Lower3): when the operands evaluate to xs and `decWL q.args` reads them as cs, then
  `cs.map encW = xs`. For `bits w` that is "zero-extended"; for `int` it holds of every word.
  - It is `StepSem`'s `mop` case (formerly `True`) and the second conjunct of `StepOk`'s.
  - `OpSim` and `opSim_ld1` take it. The six earlier classes ignore it. No root's statement text changed (MI4).
- **Discharged from S2 in `stepSem_of_srel`'s new `mop` case.** S2's `opdL_sim` gives the operands' outcomes; `wout_word_enc`
  and `mop_args_enc` carry the encoding to the list; `mopCanon_of` applies them. `wout_word_enc` is S2's `wout_word` with
  `encW c = x` added, re-proved in S3 from S2's `wout_int` and VRel's `bits` case. compiler/ is not edited.
- **`opSim_zext`** (`rep_zext`) and **`opSim_toIntU`** (`rep_toIntU`): the load alone, right on a zero-extended word. `s3ok`
  is now true for 8 of the 10 constructors; `cmp` and `chk` remain.
- **Mutant `SimMop-nocanon`** (`opSim_zext` without the invariant; the sequence is not mutated), `logs/ml-mutant-nocanon.log`,
  EXIT=1: exactly the 1 predicted error, at the value equation. Its goal, `encW (.bits hi ((x[lo])[hi])) = id x` for every
  word, is false at x = 2^lo. SimMop was restored from git's index (sha256/16 `28e25c8e37e85b0f`, equal before and after).
- **Builds:** `ml-033` green at its first run, then `ml-034` green (with `rep_zext`'s unused bound dropped), plus the mutant
  run. Audit `ml-audit-011`: 167 rows (158 + 9), each within the three. Its control fires, and `axiom_gate` reads the triple OK
  at src `4711d83cc46bff49`.
- **Owed with the next class's build:** `s3ok`'s docstring in Lower3 names the classes through Addendum 20 only. It was not
  edited after the audit, so the audit's source receipt stands. (Discharged in the `cmp` commit below, before `ml-035`.)

## `cmp` ACCEPTED (DECLARATIONS-S3 Addendum 22; row 507, the 108th head)
- **`opSim_cmp`.** The run is `movi rdx 0; ld rax s0; ld rcx s1`, then `sx w rax; sx w rcx` when `cmpSigned o`, then
  `cmp q rax, rcx; setcc cc dl`. It reads the sequence through `cmpSigned o`, whatever its value. `setcc` into the zeroed rdx is
  `boolW` (`writeView_b_bool`).
- **`cmp_val`, by cases:**
  - eq is `cc_e_sub` with `canon_eq`; ult and ule are the new `cc_b_sub` and `cc_be_sub` (x86lean's `subCF`) with
    `canon_toNat`. All three are on the representation invariant.
  - slt and sle are `cc_l_sub` and `cc_le_sub` with `sx_toInt` (core's `toInt_signExtend_of_le`), on ANY word.
- `s3ok` is now true for 9 of the 10 constructors. Only `chk` (13 operators) remains, and `s3ok` can accept it operator by
  operator.
- **Mutant `Lower3-cmpunsigned`** (`cmpSigned` false for every comparison), `logs/ml-mutant-cmpunsigned.log`, EXIT=1: exactly
  2 errors, `cmp_val`'s slt and sle cases, as predicted (Lean's bullet recovery reached sle). eq, ult, ule and `opSim_cmp`
  stayed green. The goals compare the zero-extended words signed against the w-bit signed values, which is false at
  x = 2^(w−1), y = 0. Lower3 was restored from git's index (sha256/16 `3b5ed00000d531c1`, equal before and after).
- **Builds:** `ml-035` green at its first run, then `ml-036` green after the restore, plus the mutant run. Audit
  `ml-audit-012`: 176 rows (167 + 9), each within the three. Its control fires, and `axiom_gate` reads the triple OK at src
  `591e8b102c4bbbfc`.

## `chk shl` ACCEPTED, the first faulting operator (DECLARATIONS-S3 Addendum 23 and 23a; row 507, the 109th head)
- **The check, once for the three shifts.** `shGuard C w` (`cmp q rcx, imm w; jae FAULT`) is now a definition, and `chkCode`'s
  three shift arms read through it. `chkCode_shifts` proves each list equal to the one at 766f987, so no instruction changed.
  - `guard_run` covers `cmp r, imm; jcc cc FAULT` for any condition: 2 steps, only flags and rip move, at FAULT when cc holds.
  - `shGuard_run` reads it for `.ae` (the new `cc_ae_sub`) on an amount word zero-extended at w, through `canon_toNat`. It
    reaches the next instruction when `(y[w]).toNat < w`, and `C.fault` otherwise.
- **The CL count.** x86lean has no equation for a CL count. `step_shift_cl` reduces the CL form to x86lean's imm8 step with the
  low byte of rcx as the count, by `rfl` (the definitional unfolding of `step`).
  - `stepP_shift_cl` gives one step for each kind (`shW`) on both of x86lean's count branches. The zero branch is reached at
    amount 0.
  - `cl_count`: below 64, the masked count is rcx itself.
- **`opSim_shl`.** Its run is `ldDC; shGuard; shl q rdx, cl; zx w`.
  - FAULT branch: OpSim's `none` case, after 4 steps.
  - Otherwise `zx_shl` (on ANY word x, bit by bit) gives the value.
  - It takes `canonical C.fault` as a hypothesis. `opSim_of_s3ok` moved to the new s3/S3/SimChk.lean with that parameter, and
    Step3's one call passes `canon_of_codeAt E E.fault`. `OpSim` and the nine accepted proofs are unchanged. No root's statement
    text changed.
- `s3ok` accepts `.chk .shl _`. The other twelve `chk` operators are still refused by `needMop`.
- **Mutant `Lower3-shlja`** (`shGuard`'s `jae` → `ja`), `logs/ml-mutant-shlja.log`, EXIT=1, 2 errors:
  - `shGuard_run` at SimChk.lean:110:10, the `cc_ae_sub` rewrite in its rip equation ("did not find … `Cc.ae.eval`", target
    `Cc.a.eval`). This is the predicted step, in one stage.
  - `chkCode_shifts` at 20:69, NOT predicted (23a). It is the receipt that pins the emitted lists to 766f987's, and the mutant
    changes one.
  - `opSim_shl`, `opSim_of_s3ok` and everything downstream stayed green.
  - Lower3 was restored from git's index (sha256/16 `c563594f8a17141e`, equal before and after). The restored tree's src hash
    `94e8e20641219c77` equals ml-039's; the mutant's was `3d8113943ce3720a`.
- **Builds:** `ml-037` red (4 errors: `Cpu.stopped` is not a field, so simp left it; a `hb` simp did not normalise). `ml-038`
  green with one "rfl does nothing" warning, and `ml-039` green with no warning. Plus the mutant run.
  - Audit `ml-audit-013`: 186 rows (176 + 10), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `94e8e20641219c77`.

## One shift run for the three, and `chk lshr` ACCEPTED (DECLARATIONS-S3 Addendum 24; row 507, the 109th head)
- **`opSim_shift`** is `shl`'s proof made generic. Its parameters:
  - the shift kind;
  - a pre-shift run on rdx that keeps every other register (`RdxRun`: `rdxRun_nil`, and `rdxRun_sx` from `sx_run` for `ashr`);
  - the operator's two facts: `none` at an amount not below w, and `some r` with `rep r = zxW w (shW k (f x) amount)` on a
    zero-extended first operand.
  - `apply_chk` reads `chk`'s `apply` as `Option.map (.bits w) (o.ap a b)`.
- **`opSim_shl` is re-derived** from it in four lines. Its statement is unchanged, and `shGuard_run` is untouched.
- **`opSim_lshr`.** Its run is `ldDC; shGuard; shr q rdx, cl; zx w`, with the value from `zx_lshr`. `zx_lshr` needs the FIRST
  operand zero-extended too, by `toNat`: `x >>> k` stays below 2^w.
- `s3ok` accepts `.chk .lshr _` (2 of the 13 `chk` operators).
- **Mutant `SimChk-lshrnocanon`** (`opSim_lshr`'s value fact closed by `rfl`, without the invariant),
  `logs/ml-mutant-lshrnocanon.log`, EXIT=1. Exactly 1 error, at SimChk.lean:233:80, the value equation
  `rep (x[w] >>> b) = zxW w (shW .shr x b)`, as predicted, in one stage.
  - `chkCode_shifts`, `shGuard_run`, `opSim_shift` and `opSim_shl` stayed green.
  - SimChk was restored from git's index (sha256/16 `bd5a9bc4cda59c86`, equal before and after). The tree's src hash
    `b4d27b9bd50ee07a` equals ml-041's.
- **Builds:** `ml-040` red. The generic proof elaborated at its first run; `shl`'s and `lshr`'s arguments left the kind and
  the witness as metavariables when their `simp` ran. `ml-041` green, plus the mutant run.
  - Audit `ml-audit-014`: 191 rows (186 − `apply_shl` + 6), each within the three. Its control fires, and `axiom_gate` reads
    the triple OK at src `b4d27b9bd50ee07a`.

## `chk ashr` ACCEPTED: the three shifts are done (DECLARATIONS-S3 Addendum 25; row 507, the 109th head)
- **`opSim_ashr`** is `opSim_shift` with `pre = sx w rdx` (`rdxRun_sx`), f = `sxW w` and `sar`. Its value lemma is `zx_ashr`,
  on ANY word and any k, bit by bit through `sxW_eq`. That includes amounts whose bits run past 64, where the sign of x[w] is
  read through `signExtend`.
- `s3ok` accepts `.chk .ashr _`: 3 of the 13 `chk` operators (shl, lshr, ashr).
- **Mutant `Lower3-ashrnosx`** (the `ashr` arm without `sx w rdx`), in two stages, each exactly as predicted:
  - stage 1, `logs/ml-mutant-ashrnosx.log`, EXIT=1: `chkCode_shifts` (20:69) and `opSim_ashr`'s `hcode` (234:64). Nothing else.
  - stage 2, with `SimChk-ashrnosx-thm` (the theorem reads the mutated code with pre = [], f = id),
    `logs/ml-mutant-ashrnosx-thm.log`, EXIT=1: `chkCode_shifts` (24:69, the file is 4 header lines longer) and `opSim_ashr`'s
    value equation (243:6, expected `rep ((x[w]).sshiftRight b) = zxW w (shW .sar (id x) b)`). Nothing else.
  - Lower3 and SimChk were restored from git's index (sha256/16 `8613a4b0d29a8404` and `2e8631e47e10c2d5`, equal before and
    after). The tree's src hash `9ed70049159ef35a` equals ml-043's.
- **Builds:** `ml-042` green at its first run, with three unused simp arguments in `zx_ashr`'s n = 64 branch. `ml-043` green
  with them removed. Plus the two mutant runs.
  - Audit `ml-audit-015`: 193 rows (191 + 2), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `9ed70049159ef35a`.

## `chk udiv` and `chk urem` ACCEPTED (DECLARATIONS-S3 Addendum 26 and 26a; row 507, the 109th head)
- **`divPre C`** (`test q rcx, rcx; jz FAULT; movi rdx 0; div q rcx`) is now a definition. udiv adds `mov q rdx, rax`, and urem
  adds nothing. `chkCode_divs` proves both lists equal to 766f987's.
- **`divPre_run`, once for both.** At FAULT after 2 steps when rcx = 0; otherwise, after 4 steps, rax and rdx hold the quotient
  and remainder words.
  - The test is `tguard_run` (`test r, r; jcc cc FAULT` for any cc) with the new `cc_e_logic`.
  - **`stepP_div_q`.** x86lean has no success equation for `div`. This one is `step` unfolded, with `divPairU_q` (rdx = 0 and
    rcx ≠ 0 make `divPairU` answer). The six oracle draws for the flags are not stated.
  - The step "rdx is 0 when the `div` runs" is its own line.
- **`opSim_divu`, generic over the tail** (`QRRun`: `qrRun_mov` gives the quotient, `qrRun_nil` the remainder). The values need
  the invariant on BOTH operands:
  - `canon_zero`: the jump is taken exactly at §3's fault;
  - `rep_udiv` and `rep_umod`: the quotient and remainder words are the representations of the w-bit quotient and remainder.
- `s3ok` accepts `.chk .udiv _` and `.chk .urem _`: 5 of the 13 `chk` operators.
- **Mutants, each exactly as predicted:**
  - `Lower3-divhi1` (`movi rdx 1` in `divPre`), `logs/ml-mutant-divhi1.log`, EXIT=1: `chkCode_divs` (247:44) and
    `divPre_run`'s rdx-is-0 step (337:38, goal `False`). Nothing else. Lower3 was restored (sha256/16 `da309f33e2c9d9cc`, equal).
  - `SimChk-uremquot` (as refined by 26a: urem's value fact closed with `rep_udiv`), `logs/ml-mutant-uremquot.log`, EXIT=1:
    exactly 1 error, `opSim_urem`'s value equation (439:48). Its expected type is `rep (x[w] % y[w]) = (x % y as a word)`, and
    it was given the quotient's equation. SimChk was restored (sha256/16 `64b9ce7923d5581e`, equal).
  - The tree's src hash `d10be56e0634f5e5` equals ml-046's.
- **Builds:** `ml-044` red, with 6 errors. Their common cause: simp writes the goal's zero as `0#64` but does not rewrite a
  hypothesis passed to it, so `hy`, `hb` and `hd` never fired. The fixes are `if_pos`/`if_neg` through `simpa`, and
  `divPairU_q` generalised over the high half. `ml-045` green with three unused simp arguments, and `ml-046` green without them.
  Plus the two mutant runs.
  - Audit `ml-audit-016`: 207 rows (193 + 14), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `d10be56e0634f5e5`.

## `chk subNuw` and `chk addNuw` ACCEPTED (DECLARATIONS-S3 Addendum 27; row 507, the 109th head)
- **`opSim_subNuw`.** Its run is `ldDC; cmp q rdx, rcx; jb FAULT; sub q rdx, rcx`.
  - `rguard_run` is `guard_run` with a register operand.
  - The jump is `cc_b_sub` read through `canon_toNat` on both operands.
  - The value is `rep_subnuw` (core's `toNat_sub_of_le` on both sides).
- **`opSim_addNuw`.** A shared prefix lemma covers `ld; ld; add`: rdx = x + y, and the flags are `Flags.add`.
  - At w < 64, `nuwFit_run` follows. It is `fitc_run`, which is generic in the count, with the count fact `nuw_count` given as
    its side condition.
  - `fitc_run` uses the new `stepP_shr_imm` and `cc_ne_logic`, and `nuw_fit_iff` (`v >>> n = 0 ↔ v < 2^n`).
  - The sum does not wrap below 2^33 (`width_lt64`: w < 64 → w ≤ 32).
  - At w = 64, `jb` is the new `cc_b_add` (x86lean's `addCF`).
  - The value is `rep_add_nowrap` in both cases.
- `s3ok` accepts `.chk .subNuw _` and `.chk .addNuw _`: 7 of the 13 `chk` operators.
- **Mutants, each exactly as predicted:**
  - `Lower3-nuwfitw1` (`nuwFit`'s count w + 1), `logs/ml-mutant-nuwfitw1.log`, EXIT=1: exactly 1 error, `nuwFit_run`'s
    `nuw_count` rewrite (588:65; target `shiftCount .q (ofNat 8 (w.n + 1)) = w.n`). The side condition is the count's equality,
    from which `fitc_run` derives non-zero.
  - `SimChk-subnuwnocanon` (`opSim_subNuw`'s value fact by `rfl`, without the invariant), `logs/ml-mutant-subnuwnocanon.log`,
    EXIT=1: exactly 1 error, the value equation (515:69): `x - y` against `encW (.bits w (x[w] - y[w]))`.
  - Lower3 and SimChk were restored (sha256/16 `e029b8110656ff3d` and `8636fe730b46e284`, equal before and after). The tree's
    src hash `13acd2a9edc5887d` equals ml-049's.
- **Builds:** `ml-047` red (13 errors):
  - `width_lt64`'s `simp_all`;
  - a `show` that changed only the first conjunct;
  - a `;` that bound inside a `have … := by decide`;
  - the zero normal form again (a hypothesis passed to simp).
  `ml-048` red at one "no goals" `rfl`. `ml-049` green, with no warning in ModRep or SimChk. Plus the two mutant runs.
  - Audit `ml-audit-017`: 221 rows (207 + 14), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `13acd2a9edc5887d`.

## `chk mulNuw` ACCEPTED (DECLARATIONS-S3 Addendum 28; row 507, the 109th head)
- **w < 64.** `ldDC; imul q rdx, rcx; nuwFit`, through SimMop's `stepP_imul_rr` and `nuwFit_run`. Operands below 2^32 give a
  product below 2^64 (`Nat.mul_lt_mul''`, core's `toNat_mul_of_lt`), and the value is the new `rep_mul_nowrap`.
- **w = 64.** `ldAC; mul q rcx; jo FAULT; mov q rdx, rax`.
  - **`stepP_mul_q`.** x86lean has no one-operand `mul` success equation; this is `step` unfolded. rax and rdx get the low and
    high halves, and OF is (high ≠ 0).
  - `mul_hi_zero`: the high half's word is 0 exactly when the product is below 2^64. `mul_lo`: the low half's word is `x * y`.
- `s3ok` accepts `.chk .mulNuw _`: 8 of the 13 `chk` operators.
- **Mutant `SimChk-mulnuwnocanon`** (the w < 64 value fact by `rfl`, without the invariant), `logs/ml-mutant-mulnuwnocanon.log`,
  EXIT=1. Exactly 1 error, `opSim_mulNuw`'s w < 64 value equation (796:42): `x * y` against `encW (.bits w (x[w] * y[w]))`,
  as predicted. SimChk was restored (sha256/16 `56354040b33eca9c`, equal before and after). The tree's src hash
  `9adf84bd8efa864e` equals ml-054's.
- **Builds:**
  - `ml-050` red. omega rejects a product of two variables, and heartbeat timeouts followed.
  - `ml-051` red, still timing out at the raised budget. The cause was found: `exact codeAt_tail c3` had to equate
    `u3.rip + 6` with `u3.rip + ofNat (AI.size …)`, and the unifier unfolded `u3` (a `set` of `stepP p u2`) instead.
  - `ml-052` red at the one remaining goal, `u3.rip + 6 = u3.rip + 6#64`.
  - `ml-053` green with the raised budget. `ml-054` green WITHOUT it, so no `maxHeartbeats` option is left in SimChk.
  - Plus the mutant run.
  - Audit `ml-audit-018`: 226 rows (221 + 5), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `9adf84bd8efa864e`.
- **Lesson, for the next proofs:** state a jcc's not-taken rip in `codeAt_tail`'s own form
  (`pc + ofNat (AI.size C (.jccA …))`). Never use `+ 6` where `codeAt_tail` must match it through a `set` variable.

## `chk addNsw`, `subNsw` and `mulNsw` ACCEPTED (DECLARATIONS-S3 Addendum 29; row 507, the 110th head)
- **`opSim_nsw`, once for the three**, generic over o (`nswOp`) and the exact integer operation `nswZ o`. §3's meaning is its
  `hap` argument. It uses no invariant: the operands are read through `sx`, or at 64 as the words themselves.
- **w < 64.** `ldDC; sx w rdx; sx w rcx; OP; mov q rax, rdx; sx w rax; cmp q rax, rdx; jne FAULT; zx w`.
  - `stepP_nsw` steps add, sub or imul.
  - `nsw_exact`: at w ≤ 32 the 64-bit result reads as the exact integer. Core's toInt bounds and its three
    `toInt_*_of_not_s*Overflow` lemmas do this; for mul the product bound is core's `toInt_mul_toInt_le`.
  - `sx_fit`, generic in 0 < n ≤ 64: `sxW n r = r ↔ fitsS n r.toInt`, through `bmod` (`toInt_setWidth`, `bmod_bmod_of_dvd`,
    `le_bmod`, `bmod_lt`, `bmod_eq_of_le`).
  - The test is `rguard_run` with `cc_ne_sub`. The value is `zx_bin` with the new `sx_setWidth`.
- **w = 64.** `ldDC; OP; jo FAULT`. OF is `!fitsS 64` of the exact integer: `eval_o_add`, `eval_o_sub` and imul's `mulFlags`,
  through `fitsS64` (`fitsS 64 = inRange`, by `rfl`) and `inRange_iff`.
- `s3ok` accepts `.chk .addNsw _`, `.chk .subNsw _` and `.chk .mulNsw _`: 11 of the 13 `chk` operators. Left: sdiv, srem.
- **Mutant `Lower3-nswsub`** (chkCode's addNsw arm emits `nswCode C .sub w`), `logs/ml-mutant-nswsub.log`, EXIT=1.
  - Exactly 1 error, at `opSim_addNsw`'s `hap` argument (1033:43), as predicted. Its goal is `if fitsS w (a + b) then some
    (a + b) …` against `if fitsS w (a − b) then some (a − b) …`. Only S3.SimChk failed.
  - The implicit o was filled with sub by the code argument's `rfl`, so the run itself was proved for sub. One stage, at the
    meaning.
  - Lower3 was restored from the index (sha256/16 `784dc99803c30829`, equal before and after). The tree's src hash
    `63446411a17a32d8` equals ml-057's.
- **Builds:**
  - `ml-055` red, 1 error: `sx_setWidth`'s `simp` rewrote `getLsbD` to the `x[i]` form before the setWidth/signExtend lemmas
    fired. Fixed by unfolding with `simp only` first, as `sxW_eq` does.
  - `ml-056` green. `ml-057` green with four dead tactic arguments removed (three unused `if_true`/`if_false`, one
    `all_goals rfl` that did nothing). No warning is left in the new code.
  - MI1 is now 57 (l2 6 · compiler 9 · s3 42). One mutant run beside them.
  - Audit `ml-audit-019`: 243 rows (226 + 17), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `63446411a17a32d8`.

## `chk sdiv` and `chk srem` ACCEPTED: all 13 `chk` operators, every layer class (DECLARATIONS-S3 Addendum 30 and 30a; row 507, the 110th head)
- **`opSim_divs`, once for both**, over `QRRun` (sdiv `[mov q rdx, rax]`, srem `[]`). It uses no invariant and has no case on w.
- **The guard.** Lower3 restates `sdivPre` through `intMinW` and `sdivGuard`; `chkCode_sdivs` (`rfl`) pins 0087484's list, and
  Place3's `mopCode_er` unfolds `sdivGuard`.
  - `sdivGuard_run` runs the 9 instructions: FAULT at B = 0 (2 steps) or at A = M ∧ B = allOnes (9 steps), else through, with only
    rdx changed.
  - `sdiv_guard_zero` is the zero test.
  - `sx_eq_iff`, `intMinW_toInt`, core's `toInt_intMin_of_pos` and `toInt_allOnes` make the guard §3's `sdivBad`.
- **cqo and idiv.**
  - `stepP_cqo` is from x86lean's `step_cqto`.
  - `stepP_idiv_q` is `step` unfolded through `divPairS_q`, with `dividendS_sign` (rdx:rax reads as rax's signed value) and
    `ofNat_emod_toNat`.
  - The quotient's range is derived, never assumed: q = `(a.sdiv b).toInt` by core's `toInt_sdiv_of_ne_or_ne`, which lies in w
    signed bits.
- **The values:** `rep_sdiv` and `rep_srem`, through `zx_ofInt64` and core's `toInt_sdiv_of_ne_or_ne` and `toInt_srem`.
- **`s3ok` now accepts every class.** Its `| _ => false` arm and `opSim_of_s3ok`'s wildcard are removed. `needMop`'s 2⁶¹ refusal
  and `mop_refused` stay; they refuse no class now. No root's statement changed.
- **Mutant `Lower3-intminoff`** (`intMinW w = ofInt 64 (−2^(w−1) + 1)`), `logs/ml-mutant-intminoff.log`, EXIT=1.
  - 2 errors, both in `intMinW_toInt` (ModRep 448): the semantic location.
  - The predicted receipt `chkCode_sdivs` was NOT reached, because SimChk imports ModRep. 30a records the miss.
  - Lower3 was restored from the index (sha256/16 `2e249141a9e0d119`, equal before and after). The tree's src hash
    `a963a1f29666f09c` equals ml-059's.
- **Builds:**
  - `ml-058` red, 3 errors from 1 cause: `stepP_cqo`'s `{ s with … }` broke across a line at a lower column, so the instance ended
    after `regs` and e6 read `rip := u5.rip`.
  - `ml-059` green. No warning in the new code; the Lower3 and Place3 warnings are the same set as ml-057's.
  - Both builds queued 10–25 min on the fleet lock behind mojave's r28 and its export. They were registered as executors.
  - MI1 is now 59 (l2 6 · compiler 9 · s3 44). One mutant run beside them.
  - Audit `ml-audit-020`: 261 rows (243 + 18), each within the three. Its control fires, and `axiom_gate` reads the triple OK at
    src `a963a1f29666f09c`.

## SUMMARY: the fixed-width layer at S3, every class accepted (row 507's S3 close, step 1; the 111th head)
One place for the whole S3 stage of the layer. Each line points to the section above that holds its evidence. Counts were derived
from s3/logs, compiler/logs and l2/logs at f597464 (`ls … | grep -E '^ml-[0-9]{3}\.log$'`, and one `saltbuild EXIT=` line read from
each log), not copied from the sections.

- **Constructors: 10 of 10.** Each class is `s3ok`, and its `sim_mop` case is proved through `OpSim`.
  - On ANY operand word: `bin` and `un` (Add. 18) · `trunc` and `ofInt` (19) · `sext` and `toIntS` (20). *(2026-12-08, O88:
    their PROOFS ignore the invariant. Their theorems state `OpSim`, which since a57dd14 carries `cs.map encW = xs` for every
    class (section 21: "`OpSim` and `opSim_ld1` take it"), so no class is proved on any word. The premise is discharged inside
    `stepSem_of_srel`, and no root's statement changes.)*
  - On the representation invariant `MopCanon` (21): `zext` and `toIntU` (21). `cmp` (22) uses it for eq/ult/ule; slt and sle go
    through `sx`, on any word.
  - `chk`: all 13 operators, listed next.
- **`chk`: 13 of 13.** Each faults exactly at §3's condition (OpSim's `none` branch), and answers otherwise.
  - The shifts, through `shGuard` and the CL count. The guard reads the amount through the invariant. `shl` (23), `lshr` (24, which
    also needs the first operand zero-extended), and `ashr` (25, on any first operand). One run serves all three: `opSim_shift`.
  - `udiv` and `urem` (26): `divPre`, with the invariant on both operands, and one run, `opSim_divu`.
  - `subNuw` and `addNuw` (27), `mulNuw` (28): the invariant on both operands. At w = 64, x86lean's `addCF` and OF.
  - `addNsw`, `subNsw` and `mulNsw` (29): no invariant, one run, `opSim_nsw`. Below 64, `nsw_exact` and `sx_fit`. At 64,
    OF = !fitsS 64.
  - `sdiv` and `srem` (30): no invariant, no case on w, one run, `opSim_divs`. The guard is `sdivBad`, and the quotient's range is
    derived from core's `toInt_sdiv_of_ne_or_ne`.
- **The staging device is inert.** `s3ok` has no `| _ => false` arm. `needMop`'s 2⁶¹ refusal and `mop_refused` stay, and they
  refuse no class. No root's statement text was changed by any section. That is each section's own reading; MI4's diff against
  the pre-layer sha 859bce8 is RESULTS-18's.
- **x86 forms:** the 39 forms of Add. 17's sequences are all TESTED in x86lean's roster at 6f85116 (17a). *(2026-12-08, O88:
  "39" is reproducible from no public file. Add. 17's forms are 35, with 41 witness ids, each listed with its bytes at 6f85116
  at the end of DECLARATIONS-S3, "17a's forms, by witness"; no form lacks one.)* Later sections restated
  those lists through definitions (`shGuard`, `divPre`, `sdivGuard`), each pinned to the earlier list by an `rfl` receipt
  (`chkCode_shifts`, `chkCode_divs`, `chkCode_sdivs`), so no form was added. A limit that predates the layer stands: the roster has no register column (r12–r14, `setcc` outside al, and a backward `jcc rel32` were never run
  differentially). It is S3's limit, not the layer's.
- **Mutants:** 15 in s3/, with 19 runs: four of them took two stages (nozx, nozx2, nosx, ashrnosx). All 19 read `saltbuild EXIT=1`.
  compiler/ has 1 more (S2's `fault0`, 2 runs, both EXIT=1). Each original was restored from git's index, and its sha256/16 was
  equal before and after.
  - **Misses observed AFTER the build, each in its own sub-addendum written after the run:**
    - 18a: the location inside the declaration. The code-shape step went red, not the rdx equation, and a second stage reached the
      claim.
    - 23a: one location was not predicted, the receipt `chkCode_shifts`.
    - 30a: the module order. The receipt `chkCode_sdivs` was not reached, because SimChk imports ModRep.
  - **Corrected BEFORE the build, each held as refined:** 19a (an implicit filled by `rfl` moves the error to the next argument)
    and 26a (`uremquot` as first written could not go red at the value fact).
  - Every other mutant went red exactly where its addendum predicted.
- **Builds (MI1's instrument, counted beside it, not scored here):**
  - By project: **l2 6 (1 green, 5 red) · compiler 9 (4, 5) · bridge 0 · s3 44 (27, 17) = 59**.
  - Audits and mutant runs are outside that count. s3 has 18 audits, each with a control. The last is `ml-audit-020`, which
    `axiom_gate` reads (re-run by this head) as OK, rows=261, src a963a1f29666f09c. *(2026-12-08, O88: 16, not 18, at
    f597464 and at this SUMMARY's commit 68492c9: ml-audit-003 and -006 to -020, each with its control; eighteen is the span
    003..020 read as a count. 001, 002, 004 and 005 are l2's (001), compiler's (002, 005) and bridge's (004). K-M2 later adds
    -021 and -022, so master's s3 holds 18 and its last is ml-audit-022.)*
  - **Attribution, declared for RESULTS-18 and not ruled here:** two s3 logs, ml-011 and ml-012, were added by 99b3df8, which also
    edits S2's Lean files (compiler/VIRC). Under the "file its commit touches" clause, S3 reads 42–44 and compiler/ (S1 + S2)
    9–11. No other s3 log's commit touches a Lean file outside s3/; they touch compiler/'s .md records only. compiler/'s count
    does not split into S1 and S2 by project. MI3 ("S3 takes the most") reads the same under every split, since 42 > 11.
- **Left for row 507's close:** K-M2 (OBJECT-MODINT §5, ruled as one theorem; MI5 counts its builds), E1's six re-pins
  (`ml-pin-<p>`, beside MI1), then the layer's first code PR.

## K-M2: no `int` arithmetic ⇒ no OVERFLOW check and no OVERFLOW ending (DECLARATIONS-S3 Addendum 31 and 31a; row 507, the 111th head)
- **The theorem, `S3.compile_x86_noarith`** (s3/S3/NoArith.lean, a new file; S3.lean gains the import; no other file edited). It
  takes `compile_x86`'s hypotheses plus `Tm.noArith e = true` and concludes:
  - (0) for every x and pc, `gen` of main and of every table entry is the same under `C.withOvf x`. The code never names the
    OVERFLOW exit's address.
  - (1)–(3) `compile_x86`'s clauses with every OVF disjunct removed; RES with `ResWhy` stays the other exit.
  - It names no program. It uses no `SrcInRange`, and K5's `compile_noovf` is untouched.
- **S2, with no typing, layout or value premise:**
  - `lower2T_noOvf` (with `lower2A_noOvf` and `lower2L_noOvf`, by Table.lean's recursion). The `inferA`-dependent arms (fst, snd,
    inl, inr, case) are decided by `cases` on `inferA` before the equation unfolds.
  - `evalW_ne_ovf` holds in any environment.
  - `stepW_keeps` keeps the invariant `NoOvfSt`, whose continuation clause is the opaque `KOk` with `KOk_cons`. Its not-`.ovf` half
    is VIRC's existing `stepW_noovf`.
  - `wn_noovf` extends it to every run, and `lower_noovf` gives K-M2 at S2 from any environment and memory.
- **S3:** `evalTo_ovf` and `gen_ovf` by induction, with one-line `rfl` lemmas for the generators that never read `ovf`.
  `dispatch_ovf` goes by induction on the fuel. `arithCode_ovf` covers the unchecked operators.
- **Witnesses:** `noArith_rejects_mul` (`run_ovf`'s program reads `false`) and `noArith_accepts_cmp_max` (`true`), by `decide`.
- **Mutant `NoArith-mulok`** (`Prim.isArith .mul` false), `logs/ml-mutant-mulok.log`, EXIT=1. It went red exactly as 31a
  refined it, with 2 errors, both in S3.NoArith, in file order:
  - `noArith_rejects_mul`'s `decide` (53:2);
  - `primW_noOvf`'s `mul` arm (111:38, `case h_3`, the goal reduced to `False`).
  - Addendum 31's first wording named only `primW_noOvf`. 31a added the witness before the build.
  - NoArith was restored from git's index (sha256/16 `a1309ffd2010eeae`, equal before and after). The restored tree's src hash
    `4ae26b2739c890bb` equals ml-063's and ml-064's.
- **Builds:**
  - `ml-060` was queued and then stopped before it took the lock: it has no EXIT line, so it is not a build. It was stopped
    because the proof was being edited while it waited, and its header's src hash would have named sources it did not compile.
  - `ml-061` red, 1 error: `stepW_keeps`. simp_all rewrote the continuation clause into a pair-binder form it could not use, and
    its partial progress kept `first` from trying the next arm. The fix is `KOk`.
  - `ml-062` green with 2 lint warnings. `ml-063` green with none.
  - `ml-064` is the rebuild after the mutant restore, the audit's receipt. `ml-audit-021`'s gate read FAIL, correctly, because the
    mutant ran between ml-063 and the audit.
  - **MI5: the commit range that adds K-M2 (6217def onwards) carries 4 builds, ml-061 to ml-064** (each a log with a
    `saltbuild EXIT=` line; ≤ 20 predicted; scored at RESULTS-18). MI1 is now 63 (l2 6 · compiler 9 · s3 48).
- **Audit `ml-audit-022`**: 297 rows (261 + the 36 theorems of NoArith, the list derived from the file by `grep ^theorem`), each
  within the three; `compile_x86_noarith` reads `[propext, Classical.choice, Quot.sound]`. Its control `ml-audit-control-022`
  fires (sorryAx; Lean.trustCompiler), and `axiom_gate` reads the triple OK at src `4ae26b2739c890bb` (re-run after the logs'
  redaction).

## NOTE (2026-11-30, the 112th head): the SUMMARY's attribution, corrected by RESULTS-18 (the text above is not edited)
The SUMMARY's builds line reads "S3 reads 42–44 and compiler/ (S1 + S2) 9–11", and it names only ml-011 and ml-012 as ambiguous.
`harness/mi_counts.py` (RESULTS-18, MI3) finds that ml-007 to ml-010 (compiler/logs) were added by the same commit, 99b3df8, which
touches s3's Lean too. At bba9714 the ranges are S1+S2 **5 to 11** and S3 **46 to 52**. MI3 reads the same under both.
