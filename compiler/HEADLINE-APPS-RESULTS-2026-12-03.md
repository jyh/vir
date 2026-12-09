# HEADLINE-APPS-RESULTS 2026-12-03 — the further library theorems RESULTS-12..18 name (STATUS row 682)

The second Lean-arm list beside `compiler/HEADLINES-COMPILER.tsv` (row 675): `compiler/HEADLINES-RESULTS12-18.tsv`, 144 rows, read by
`harness/headline_apps.py --sha 9675539 --list compiler/HEADLINES-RESULTS12-18.tsv`.

## The list
- **Source (f), 55 rows:** every backticked identifier in RESULTS-12.md … RESULTS-18.md at 9675539 that resolves to a library
  theorem/lemma in the compiler-arm directories (compiler, bridge, s3, k5, k7, deflate) and is not a row of the compiler list.
  The row-675 generator was re-sourced for this (seat scratch `gen_results_list.py`); search columns are pin-aware as there.
- **WORD, 5 tokens left out:** the RESULTS sentence uses the token for something other than the library theorem of
  that name:
  - `closed`: RESULTS-18: "`L2.Y5.closed` and `L2.Y5.open`": a count.py row name, not compiler/VIRC/Sim.lean's lemma
  - `letE`: RESULTS-12 K4: "S3 emits `push`/`pop` (entry stub, every program; `letE`)": the IR let, not a theorem
  - `push`: RESULTS-12 K4: "S3 emits `push`/`pop`": an x86 instruction
  - `reject`: RESULTS-16 NE3: "(Entry.lean, the `reject` helper and its five call sites)": a helper, not deflate's theorem
  - `store`: RESULTS-15: "every `load`/`store` omitted": the IR operation
- **PIN, 2 names with more than one library declaration:**
  - `det_stuck` → `compiler/VIRC/S2.lean:88`: RESULTS-15: "`WN.det_stuck` and `WN.from_stopped` exist in `compiler/VIRC/S2.lean`"
  - `sim_step` → `s3/S3/Step3.lean:96`: RESULTS-15: the nocheck flag "threaded as a premise through 4 (`sim_step`, `s3_run`, `s3_refines`, `s3_refines_lower3`)": the S3 lemma
- **Chain closure (e), 89 rows:** the enclosing library theorems of every undecided application, found in
  4 passes (row 681's
  `chain_close.py`, used for the names only), then added through the generator so each row's search is pin-aware.
- Pin-dropped search projects: 49 rows. A project that reaches a row's home only through a git pin at which the
  theorem is not declared is left out of that row's search (it builds the pinned sources; a same-named hit there is a copy).

## The table at 9675539
⚠️ SUPERSEDED for quoting: these are the figures at 9675539. The current ones are ADDENDUM 5's (the tool at 3c5c158, which
follows macros), every ground log-confirmed in ADDENDUM 8 (the tool at c47700e): all 144 rows 134 / 10 / 0, the 55
RESULTS-named rows 55 / 0 / 0, and the 10 UNGROUNDED are the E-C2 rows. The witnesses' limits: ADDENDUM 10's READ (none of
ADDENDA 1 and 2's remains). ADDENDUM 12: the same under the tool at 8e8a7be, which credits a closed theorem (0 roots).
- **All 144 rows: GROUNDED 112, UNGROUNDED 32, OPEN 0.**
- **The 55 RESULTS-named rows: GROUNDED 47, UNGROUNDED 8, OPEN 0.**
  UNGROUNDED: `k7.five_exits`, `k7.pletOp_rule`, `k7.pletRet_rule`, `k7.ppre_pure`, `s3.zx_add`, `s3.zx_neg`, `s3.zx_not`, `s3.zx_sub`.
- The 89 chain rows: GROUNDED 65, UNGROUNDED 24, OPEN 0.
- **20 ROOTS** (UNGROUNDED, no library and no probe application). Every UNGROUNDED row is applied only along chains
  that end at these:
  - 4 are E-C2 driver theorems, VACUOUS as stated (errata/ERRATA-COMPILER.md): `k7.deflate_x86`, `k7.deflate_x86_N`, `k7.router_served_x86`, `s3.driver_x86`.
    No closed witness exists for them as stated; their tied twins are witnessed (row 680).
  - 16 others: `compiler.compile_converse`, `compiler.s1_converse`, `compiler.s2_refines_noovf`, `k5.deflate_refines_noovf`, `k7.deflate_driver`, `k7.five_exits`, `k7.router_refines`, `s3.zx_add`, `s3.zx_and`, `s3.zx_mul`, `s3.zx_neg`, `s3.zx_not`, `s3.zx_or`, `s3.zx_rep`, `s3.zx_sub`, `s3.zx_xor`. They are the next witness rows.
- SKIPPED: 23 names have a same-named copy declared in some file of their search; 23 of them are GROUNDED, so the copies' qualified mentions (which the tool leaves to a hand read) cannot move a verdict.

## The instrument
`harness/headline_apps.py` read a namespace-prefixed declaration header (`theorem WN.det_stuck`) as UNREADABLE, while every other
declaration reader in it already takes the prefix. Selftest arm A20 (a `theorem NS.pre` header and its one use) was added
first and FAILED on the old check (20 arms, 1 failed); the check then takes an optional prefix, A20 passes, and the new
mutant `noprefix` (the old check) reds A20 alone. Selftest 20 arms, 0 failed; mutants 12, 0 not red.

## LIMITS
- WORD and PIN are readings of the RESULTS text, each with its sentence above; every other row is derived.
- The tool's own limits apply (text, not elaborated terms; a use that never writes the name is not seen).

**ADDENDUM 1 (STATUS row 686): closed witnesses for 13 of the 20 roots, at a597efa.** Each witness file was
committed with its prediction before any in-tree build, and every in-tree log matches its prediction on every field.
- Witnessed (13): `k5.deflate_refines_noovf`, `k7.deflate_driver`, `k7.five_exits`, `k7.router_refines`, `s3.zx_add`, `s3.zx_and`, `s3.zx_mul`, `s3.zx_neg`, `s3.zx_not`, `s3.zx_or`, `s3.zx_rep`, `s3.zx_sub`, `s3.zx_xor`.
- **The 55 RESULTS-named rows: GROUNDED 52, UNGROUNDED 3, OPEN 0** (at 9675539:
  47 / 8 / 0). UNGROUNDED: `k7.pletOp_rule`, `k7.pletRet_rule`, `k7.ppre_pure`.
  - READ, not a tool verdict AT THIS SHA (since ADDENDUM 5 the tool reads it, GROUNDED): those three are applied by `k7.dF_ptriple`, which is GROUNDED, through the `pld` and `ppl` macros
    (k7/K7/RouterEntry.lean:81 and :83 write them; `dF_ptriple`'s proof invokes the macros, :107–108). A macro's use never
    writes the name at the use site; that is the tool's declared limit.
- All 144 rows: GROUNDED 126, UNGROUNDED 18, OPEN 0.
- Roots left (7): `k7.deflate_x86`, `k7.deflate_x86_N`, `k7.router_served_x86`, `s3.driver_x86` (E-C2, vacuous as stated), and
  `compiler.compile_converse`, `compiler.s1_converse`, `compiler.s2_refines_noovf`.
- LIMITS of the witnesses: `deflate_driver` and `deflate_refines_noovf` are read at k = 0 at the empty stored block (their
  premises are the point; `deflate_refines_noovf`'s conclusion stays a statement over runs); `router_refines` is applied at
  row 680's zero world with its four premises proved, its conclusion not read at a run; `five_exits` is applied at row 680's
  checked rig; the ModRep lemmas are read at two widths.


**ADDENDUM 2 (STATUS row 686): closed witnesses for the last 3 non-E-C2 roots, at 388c6d4.** The witness file was
committed with its prediction before any in-tree build (8c8de27), and both in-tree logs match it on every field (388c6d4).
- Witnessed (3): `compiler.compile_converse`, `compiler.s1_converse`, `compiler.s2_refines_noovf`, all at one closed program, P = (λx:int. x + 1) 5 (the library's `run_call` program),
  in compiler/probes/ConverseWit.lean; its red is compiler/mutants/ConverseWitRed.lean (the argument 2^63 - 1).
- Rows whose verdict moved (5): `compiler.compile_converse`, `compiler.s1_converse`, `compiler.s1_converse_from`, `compiler.s2_converse`, `compiler.s2_refines_noovf`, each UNGROUNDED → GROUNDED (the two not witnessed directly reach a
  witness through the list's chain rows).
- **The 55 RESULTS-named rows: GROUNDED 52, UNGROUNDED 3, OPEN 0** (at a597efa:
  52 / 3 / 0). UNGROUNDED: `k7.pletOp_rule`, `k7.pletRet_rule`, `k7.ppre_pure`, ADDENDUM 1's macro READ, unchanged.
- All 144 rows: GROUNDED 131, UNGROUNDED 13, OPEN 0 (at a597efa: 126 / 18 / 0).
- Roots left (4): `k7.deflate_x86`, `k7.deflate_x86_N`, `k7.router_served_x86`, `s3.driver_x86`, the E-C2 roots, vacuous as stated. No non-E-C2 root is left.
- The row's design named M1 or M5 as the program. Neither is accepted: M1 allocates, which S2 rejects, and M5's inner λ is
  not closed, which C2 rejects (both decided in a scratch build).
- LIMITS of the witnesses: one program, closed (Γ₀ = []), at the empty store with no live region, so `Layout` and `MemRel`
  hold vacuously and no region operation runs. The IR and word runs are decided by evaluation and carried into `IRN` and `WN`
  by bridges proved in the probe. `InRangeRun` is decided over every state the IR run reaches, and IR determinism makes that
  cover every run. `s2_refines_noovf` is also applied to P's own IR run (`wNO1`), so its conclusion is read at a run.

**ADDENDUM 3 (STATUS row 688): a second witness for the converse family, at a LIVE REGION, at 481b601.** It lifts ADDENDUM 2's
limit (the empty store, where `Layout` and `MemRel` hold vacuously). compiler/probes/ConverseWit2.lean applies the same three
theorems at a store with one region of two cells (7 and 42) laid out at address 64, to a program that reads cell 1, writes
it to cell 0 and returns the capability; `s1_converse` takes it closed by the library's `instL`. Its red
(compiler/mutants/ConverseWit2Red.lean) changes one word of the word memory, which the runs cannot see: `MemRel` is its one
error. The prediction was committed before any in-tree build (b1efcf7); both logs match it on every field (481b601).
- Witness counts that moved (3): `compiler.compile_converse` (1 → 2), `compiler.s1_converse` (1 → 2), `compiler.s2_refines_noovf` (1 → 2).
- No verdict moved: all 144 rows GROUNDED 131, UNGROUNDED 13, OPEN 0, as at 388c6d4.
- LIMITS: one region and one program; the cells hold small ints; the store is built directly, not by a run of `alloc`.

**ADDENDUM 4 (STATUS row 689): `k5.deflate_refines_noovf` read AT A RUN, at 6083450.** It lifts ADDENDUM 1's limit for that
root (its conclusion, a statement over source runs, was not read at one). k5/probes/DeflateRunWit.lean keeps the k = 0
application at the empty stored block and applies its conclusion to DEFLATE's own first step from the initial store: the
library's correctness theorem `deflate.correct` at that block, with DEFLATE's run accepting it (row 684's `bS_spec`), gives
an iteration to DONE, the initial store is not at DONE, so a first step exists, and `K5.stepS_steps` makes it the source run
(chosen, never typed). Its red (k5/mutants/DeflateRunWitRed.lean) changes the block's last byte, so the spec answer is false
and the route to the run fails; its one error prints as a pretty-printer timeout, so k5/probes/DeflateRunWitRedWhy.lean
records the reason: the same kernel decide proves the negation. Predicted first (df84923); all three logs match (6083450).
- Witness counts that moved (3): `deflate.correct` (0 → 1), `k5.deflate_noovf_loaded` (2 → 4), `k5.deflate_refines_noovf` (1 → 2).
- No verdict moved: all 144 rows GROUNDED 131, UNGROUNDED 13, OPEN 0, as at 481b601.
- LIMITS: the first step only, read through the correctness theorem; the run's final store is not displayed. The red reds the
  route to the run, not the existence of a first step (a rejected block also takes one).

**ADDENDUM 5 (STATUS row 690): the macro READ is now a tool verdict, at 3c5c158.** `harness/headline_apps.py` follows one-token
`macro "tok"` bodies (arm A21, red first; mutant `nomacro`): a use inside one is credited to each declaration that invokes
tok. The old tool and the new one read the same sha (c600eaf); exactly 3 rows moved, each UNGROUNDED → GROUNDED,
and no other column of any row changed: `k7.pletOp_rule`, `k7.pletRet_rule`, `k7.ppre_pure`.
- All 144 rows: GROUNDED / UNGROUNDED / OPEN 134 / 10 / 0 (old tool at c600eaf: 131 / 13 / 0).
- The 55 RESULTS-named rows: 55 / 0 / 0 (old tool: 52 / 3 / 0).
- UNGROUNDED left (10): `k7.deflate_x86_N`, `k7.deflate_x86`, `k7.drv_iter_D`, `k7.router_driver`, `k7.router_served_x86`, `s3.driver_x86_R`, `s3.driver_x86`, `s3.drv_iter_N`, `s3.drv_iter_R`, `s3.drv_iter`. These are EXACTLY the 10 UNGROUNDED rows of compiler/HEADLINES-COMPILER.tsv (the E-C2 rows, vacuous as stated).
- LIMIT (the tool's, printed with its table): `macro_rules`, `syntax`, `elab` and `notation` bodies are not followed, and an
  ordinary identifier spelled like a macro token reads as an invocation.

**ADDENDUM 6 (STATUS row 691): `k7.router_refines` READ AT A RUN, at 95dea2c.** It lifts ADDENDUM 1's limit for that root
(applied at row 680's zero world with its four premises proved, its conclusion not read at a run). k7/probes/RouterWit4.lean
applies its first clause to row 680's concrete run of the instantiated router from the zero world, which returns the
capability; the zero world, the run and `wRR` are copied by script. Its red (k7/attempts/RouterWit4Red.lean) sets the run's
fuel to 2: the router returns at its 3rd step (measured by evaluation before the red was written), so the run's `rfl` is
false. Predicted first (deca76a); both logs match, built on the second heavy slot (95dea2c).
- Witness-line counts that moved (3): `k5.loader_ok` (11 → 12), `k7.router_refines` (1 → 2), `k7.router_triple_x86_proved_p` (4 → 5) (the copied zero world names the other two).
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, as at 745002a.
- LIMIT: the first clause only (the finishing case), at one world.

**ADDENDUM 7 (STATUS row 692): `k7.deflate_driver` READ BEYOND k = 0, at 73cc1ab.** It lifts ADDENDUM 1's limit for that root
(read at k = 0, no driver call). k7/probes/DeflateDriverWit2.lean reads its conclusion, a statement over every k-step
iteration, at DEFLATE's own whole run on the empty stored block: the correctness theorem `deflate.correct` with the spec's
acceptance gives a k-step iteration to DONE (chosen, never typed), k > 0 is proved, and every one of the k driver calls
finishes. Its red (k7/attempts/DeflateDriverWit2Red.lean) changes the block's last byte, so the spec answer is false (row
689's k5/probes/DeflateRunWitRedWhy.lean proves the negation for that block). Predicted first (eee1d04); both logs match,
built on the second heavy slot (73cc1ab).
- Witness-line counts that moved (2): `deflate.correct` (1 → 2), `k7.deflate_driver` (1 → 3).
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, as at 95dea2c.
- LIMIT: one block; k is not displayed.
- READ (the author's, against ADDENDA 1 and 2's LIMITS lines): ADDENDA 3, 4, 6 and 7 lift every limit those two named but
  two: `five_exits` is applied at one rig, and the ModRep lemmas are read at two widths. Each new witness's own limits are
  in its addendum. ⟨SUPERSEDED by ADDENDUM 9's READ: `five_exits` now has a second rig; one limit remains.⟩

**ADDENDUM 8 (STATUS row 693): every GROUNDED row is now LOG-CONFIRMED, read at 9c84f45 by the tool at c47700e.** `harness/headline_apps.py` now grounds a probe application only when the probe's code writes no `sorry` and a
committed build log of that exact blob (logged-build.sh's header `file=` and `file_sha256=`) reads `saltbuild EXIT=0`
without sorryAx; otherwise the row is GROUNDED-UNLOGGED (arms A22–A25, red first; mutants `nologcheck`, `nosorry`).
- This list: 69 closed probe applications, 69 of them log-confirmed; rows with an unlogged one: 0. GROUNDED-UNLOGGED
  rows at the tip: 0. No verdict moved.
- NEGATIVE CONTROL on real data: at the prediction commit 8c8de27 (the converse probe committed, its logs not yet), the tool reads 5 rows GROUNDED-UNLOGGED: ['compiler.s1_converse_from', 'compiler.compile_converse', 'compiler.s1_converse', 'compiler.s2_refines_noovf', 'compiler.s2_converse'].

**ADDENDUM 9 (STATUS row 695): `k7.five_exits` at a SECOND checked rig, and read at each input's machine at both rigs, at
8bdd5cd.** It lifts ADDENDUM 1's limit for that root (applied at row 680's checked rig only), and its conclusion is read at a
machine for the first time. k7/probes/RouterWit5.lean builds a second rig that differs from row 680's in each free
parameter: an instruction length that is not constant (1, 3 and 7 bytes, all three in the router's code), a code base just
below the canonical limit, and a layout with ENV, STACK, BUF and CB end to end, each at its premise's bound. It then builds
the driver's call for each of A.4's five inputs at that input's own memory and reads `five_exits` there, at both rigs: ten
machines, each returning DONE with its input's CODE word. The first rig, `hliveAll` and the first application are copied by
script from k7/probes/RouterWit3.lean. Its red (k7/attempts/RouterWit5Red.lean) takes one word from the second layout's ENV,
so the ENV bound is false: the second rig's five readings carry sorryAx, the first rig's stay green. Predicted first
(ad84243); both logs match, built on the second heavy slot (8bdd5cd).
- Witness-line counts that moved (3): `k5.loader_ok` (12 → 14), `k7.five_exits` (1 → 3), `k7.router_triple_x86_proved_p` (5 → 6) (the copied block names each once; the second application and the
  second layout's proof name the first two again).
- Log confirmation: this list's closed probe applications 69 → 71, all 71 log-confirmed at 8bdd5cd. At the
  prediction commit ad84243 (its logs not yet committed) the tool read `k7.five_exits` with 3 closed applications,
  1 log-confirmed: a negative control on the new blob.
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, as at 9e1d1a2.
- LIMIT: two rigs; the step count is chosen, never displayed, and no machine run is computed. The ENV bound's tightness has
  a red; the stack's and BUF's bounds are met at values a scratch evaluation measured, with no red of their own.
- READ (the author's, against ADDENDA 1 and 2's LIMITS lines; it replaces ADDENDUM 7's READ): ADDENDA 3, 4, 6, 7 and 9 lift
  every limit those two named but one: the ModRep lemmas are read at two widths. ⟨SUPERSEDED by ADDENDUM 10's READ: none
  remains.⟩

**ADDENDUM 10 (STATUS row 696): the nine ModRep roots read at widths 16, 32 and 0, at 8b61ff2.** It lifts ADDENDUM 1's last
limit (read at 8 and 64 only). s3/probes/ZxWit2.lean applies each at 16 and 32, x86's other operand widths, at values
where the operation at that width wraps, and at 0, the lower end the premise `n ≤ 64` admits. For `zx_add`, `zx_sub`,
`zx_mul`, `zx_neg` and `zx_not` a decided fact at 16 and at 32 shows the zero-extension is load-bearing (without `zxW` the
two sides differ); at 0 only `zx_not` differs, because the 64-bit complement of 0 is all ones. Its red
(s3/mutants/ZxWit2Red.lean) asserts that width-0 difference as an equality: one error, the other eight green. Predicted
first (9fbdc2f); both logs match (8b61ff2).
- Witness-line counts that moved (9): each of the nine, 1 → 2.
- Log confirmation: this list's closed probe applications 71 → 80, all log-confirmed at 8b61ff2. At the prediction
  commit 9fbdc2f (its logs not yet committed) the tool read 9 rows with an unlogged application: the nine.
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, as at a73019f.
- LIMIT: one value pair per width; the other widths the premise admits (1-7, 9-15, 17-31, 33-63) are not read.
- READ (the author's, against ADDENDA 1 and 2's LIMITS lines; it replaces ADDENDUM 9's READ): ADDENDA 3, 4, 6, 7, 9 and
  10 lift every limit those two named. Each new witness's own limits are in its addendum.

**ADDENDUM 11 (STATUS row 697): `k7.five_exits`' five exits RUN on the machine at both rigs, at 0b06263.** It lifts ADDENDUM 9's
limit (the step count chosen, never displayed; no machine run computed). k7/probes/RouterWit6.lean runs each of A.4's five
inputs at each of the two rigs for its step count, measured first by evaluation and read into the file by script: truncated
70, bad magic 601, ACL 601, no tokens 601, emit 661, the same at both rigs. For each run the kernel decides one
TRUE equation over the five fields the conclusion reads (not stopped, `rip` at the return address, `rsp` one slot above the
frame, STATUS DONE, the CODE word); the conclusion, `five_exits`' own with the step count displayed, follows by small steps.
Its red (k7/attempts/RouterWit6Red.lean) claims the CODE word 1 for emit at the first rig, where the computed run holds 0: one
error, at the small decision. A first red, a FALSE decision over the 660-step run itself, aborted its scratch build (stack
overflow, no axiom lines), so the false part was moved to a small decision; that red never reached the tree. Predicted first
(e98481d); both logs match, built on the second heavy slot (0b06263).
- Witness-line counts that moved (3): `k5.loader_ok` (14 → 16), `k7.five_exits` (3 → 5), `k7.router_triple_x86_proved_p` (6 → 7) (all from RouterWit5's body, copied whole; the runs apply no listed root).
- Log confirmation: this list's closed probe applications 80 → 82, all log-confirmed at 0b06263. At the prediction
  commit e98481d the tool read `k7.five_exits` with 5 closed applications, 3 logged: a negative control on the new blob.
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, as at bd610cd.
- LIMIT: A.4's five inputs at two rigs; the counts are this program's at these layouts; the run is decided, not traced.

**ADDENDUM 12 (STATUS row 781): a closed library theorem is its own witness (GROUNDED-CLOSED), read at 79d685e by the tool at 8e8a7be.** `harness/headline_apps.py` now credits a list theorem in a library file whose WRITTEN statement carries no
premise (no binder but index groups; no `∀`, `Π`, `forall`, `→`, `->`, `let` or `have` before its `:=`; no `variable`
above it; no `sorry` or `admit` in its block) as its own witness. The label names ROOTS only: a closed theorem that a
grounded list theorem, a probe or an example applies reads GROUNDED (arms A26–A33, written with the shape, so red
backwards: each fails under its mutant, eight mutants).
Definitions are not unfolded (a named Prop or a triple can hide a premise), the probe rule's limit too; the report
prints each root's written statement on a ROOT line.
- This list, the tool before (the blob at 79d685e) and after, both at 79d685e: rows moved 0.
- Read closed by the text: 8; roots (GROUNDED-CLOSED): 0; every closed row that is not a root is grounded by an application too (a probe, an example or a grounded list theorem). The closed rows' written statements, copied by script:
  - `k7.F_wfB`: `Tm.wfB [tcap].length F = true`
  - `k7.F_fnOk`: `Tm.fnOk F = true`
  - `k7.F_ok2`: `Tm.ok2 F = true`
  - `k7.F_table`: `(lower2T [tcap] F []).2.length < 2 ^ 64`
  - `k7.F_need`: `S3.needW (lower2T [tcap] F []).1 ≤ 5`
  - `k7.F_tbl_nil`: `(lower2T [tcap] F []).2 = []`
  - `deflate.correct`: `CorrectStmt`
  - `deflate.safety`: `SafetyStmt`
- No verdict moved: all 144 rows GROUNDED 134, UNGROUNDED 10, OPEN 0, GROUNDED-UNLOGGED 0, GROUNDED-CLOSED 0.

**ADDENDUM 13 (STATUS row 952): a non-author read of this record (O88, row 508 part 3: 0 HIGH, 0 MED, 1 LOW, 2 NOTES), each
finding taken; no figure or verdict moves.** The fixes are row 951's commits c269de41 and c1bc01b5.
- LOW 1, ADDENDUM 5's LIMIT line ("the tool's, printed with its table"): this is the LOW in harness/HEADLINE-APPS-2026-12-03.md's
  ADDENDUM 4 again, written by the same commit, with the same reading. Before c269de41 the parenthetical means "the tool's
  docstring". From c269de41 the printed LIMITS line carries both clauses (arm A67). Nothing here was credited by spelling alone:
  at 2830435 the tokens `pld` and `ppl` stand only on their macro lines (RouterEntry.lean, lines 81 and 83) and on their two
  invocation lines (107 and 108).
- NOTE 1, the "witness counts that moved" of ADDENDA 3, 4, 6, 7, 9, 10 and 11: in every row each one lists, `red m1` moved too,
  by that commit's red, which names the same theorems. The read's counts: A3 1 → 2 three times; A4 7 → 9, 1 → 2, 0 → 1; A6
  8 → 9, 1 → 2, 2 → 3; A7 0 → 2, 1 → 2; A9 9 → 11, 0 → 2, 3 → 4; A10 0 → 1 eight times, and 1 → 2; A11 11 → 13, 2 → 4, 4 → 5.
  Read each as "(and `red m1` moved with `wit m1`)". A red never grounds a row.
- NOTE 2, the list's line "the enclosing library theorems of every undecided application": the closure left two enclosers out.
  Its own output, committed at c1bc01b5 as `compiler/chain-close-row682.out`, prints `UNRESOLVED 2` (line 95 of 129, before
  its 32 FINAL rows): `drv_iter_NS` and
  `drv_iter_RS`, each with two library declarations (s3/S3/DriverS.lean and k7/K7/DriverKS.lean), each applying `head_call`,
  and neither a row of this list. That output re-runs byte-equal at ac7f219c (the public twin of 9675539) with the tool at
  8a6dde42, over the 55 `f` rows. OPEN is 0 at every sha this record reads, so no row depends on the two; `head_call` is
  GROUNDED through another chain at 9675539. Read the line with "(two enclosers, each with two library declarations, were left
  out; OPEN 0 shows that no row depends on them)".
