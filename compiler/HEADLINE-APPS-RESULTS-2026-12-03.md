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
  - READ, not a tool verdict: those three are applied by `k7.dF_ptriple`, which is GROUNDED, through the `pld` and `ppl` macros
    (k7/K7/RouterEntry.lean:81 and :83 write them; `dF_ptriple`'s proof invokes the macros, :107–108). A macro's use never
    writes the name at the use site; that is the tool's declared limit.
- All 144 rows: GROUNDED 126, UNGROUNDED 18, OPEN 0.
- Roots left (7): `k7.deflate_x86`, `k7.deflate_x86_N`, `k7.router_served_x86`, `s3.driver_x86` (E-C2, vacuous as stated), and
  `compiler.compile_converse`, `compiler.s1_converse`, `compiler.s2_refines_noovf`.
- LIMITS of the witnesses: `deflate_driver` and `deflate_refines_noovf` are read at k = 0 at the empty stored block (their
  premises are the point; `deflate_refines_noovf`'s conclusion stays a statement over runs); `router_refines` is applied at
  row 680's zero world with its four premises proved, its conclusion not read at a run; `five_exits` is applied at row 680's
  checked rig; the ModRep lemmas are read at two widths.

