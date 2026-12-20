# RESULTS-STEPS-CARES: how soon c-ares 1.11.0's compiled count returns (STATUS-vir row 1020)

Scored 2026-12-20 by the 308th vir head against PREDICTIONS-STEPS-CARES.md, pinned at b8683820 (06:27:10 -0800) before any line of
the generator or the instance. The order: the pin commit holds the claims model (probes/steps2/cares_claims.py, written by an
executor from the row's brief as a copy of unesc_claims.py with 13 listed changes) and its output, and no generator, instance or
controls file; mk_kj_steps.py came after it: its docstring names the pin's sha, and no build is logged between bf-1280 and bf-1281
(*corrected after the read, F3: this line said "by the file's birth time", which on this machine is the last write's time*). Every build below is judged by its
`saltbuild EXIT` line.

**In one line.** On exactly the premises of `cares_count_x86j_value_reaches` (TotalKj.lean; compared in the two FILES by premises_same.py's pair (`cares`: EQUAL; its near-miss control, the value theorem, DIFFERS); *the generator's own comparison, cited here
until the follow-up read's F10, reads one string twice*), c-ares 1.11.0's count function (the vulnerable count of
CVE-2016-5180), compiled, reaches within **2,286 + 2,011 · Ln** steps of the x86 model a state that holds the value it returns, Ln
name's capability length (`cares_count_x86j_steps`, Brownfield/S2B/X86KjSteps.lean:70, bf-1281; rebuilt at bf-1295 after the read's F7, its header only). The function writes no memory, so
the value is its whole answer; the theorem says nothing of the machine's memory besides. Its axioms: propext, Classical.choice,
Quot.sound. As for every result of this layer, the code is T's reading (tools/llvm2s1.py) of clang -O0's output, and T and clang
are trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `kj_labels` | StepsCheckK's `labelsK` accepts the 11 claims (by the kernel; the term has no parameters) | bf-1281, [propext] |
| `kj_start` | the main code reaches label 0 at a price of 38, the constant 0 as x, its word 1 (Ln) the length | bf-1281, [propext] |
| `kj_cheap` | every run of the word program costs at most 38 + 2,245 + 2,011 · d, d from the length word | bf-1281, three axioms |
| `cares_count_x86j_steps` | the line above | bf-1281, three axioms |
| `kj_kx1`, `kj_kx2`, `kj_kx3` | the three controls, each `refusedK … =` the model's list | bf-1282, [propext] |
| `cares_count_x86j_steps_at` | the theorem applied to closed arguments (ClosedKjSteps.lean, by mk_closed_steps.py's new `cares` mode from ClosedKj.lean's `cares_count_x86j_value_reaches_at`) | bf-1283, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| KS1 | StepsCheckK accepts the 11 claims as they stand, at the first build that checks them; no checker line edited, no rule added | **HOLDS** | bf-1281 EXIT=0, err 0; `git diff b8683820` of StepsCheck.lean, StepsCheck2.lean, StepsCheckL.lean, StepsCheckK.lean: empty |
| KS2 | `startL` = `some (38, 0, w)`, the length word at position 1 | **HOLDS** | `kj_start`, bf-1281 (w = 0) |
| KS3 | within 2,286 + 2,011 · Ln, on exactly cares_count_x86j_value_reaches's premises, none added | **HOLDS** | `cares_count_x86j_steps`, bf-1281; premises_same.py `cares` (c459027f): EQUAL (1,406 characters), the near miss DIFFERS (1,294) |
| KS4 | the three standard axioms, nothing else, for the top theorem and the closed call | **HOLDS** | bf-1281, bf-1283 |
| KS5 | the closed call green | **HOLDS** | bf-1283 EXIT=0 |
| KS6 | at most 6 builds from the pin to the closed call, controls included | **HOLDS** | 3: bf-1281, bf-1282, bf-1283 |
| KS7 | KX1 refuses [6]; KX2 [0]; KX3 [2, 3] (the model's lists) | **HOLDS** | bf-1282 EXIT=0: each list proved equal to `refusedK`'s by the kernel |

7 of 7 hold. StepsCheckK's second instance needed no change to the checker, as the price said.

## The route, in builds
Before the pin: the printer (bf-1280; its first try, bf-1276, never started: EXIT=75, the lock wait's 90 minutes, row 1018).
After it: the instance green at its first build (bf-1281, peak footprint 0.38 GB by footprint_guard_all), the controls (bf-1282,
0.43 GB), the closed call (bf-1283, 0.22 GB). The price said 3 to 6 builds; 3 were used.

## Limits
- The bound is in Ln, name's capability length, not in z, the index of name's first zero (z < Ln, a premise). A bound in z needs
  a memory measure (StepsCheckZ's, row 1012) merged with K's let-block and FAULT rules: not done here (PRICE-STEPS-CARES).
- 2,011 is the worst price per advance of p's index (a backslash followed by a zero byte: no skip). The model's 88 word-level runs
  used at most 0.764 of the bound, and the least rate they need is 1,524: no input repeats the worst cycle. Nothing is measured on
  the compiled machine code.
- The claims model is a Python model of chkK; the kernel's acceptance of the claims (`kj_labels`) is what is relied on, and the
  model's control lists were checked against the kernel's (KS7).
- The top theorem's proof is new text, not a copy: mk_dn_steps.py's G route with this term's lemmas (EnvKj.lean's
  `kj_compile_noovf`, TransferKj.lean's `kj_value_typed`, X86Kj.lean's `kj_noFaultPV`, TotalKj.lean's `kj_typed_halts` and
  `kj_roomy`), the route `cares_count_x86j_value` itself takes. The kernel checked it; what it states is compared with the reaches
  theorem by the generator, as text.

## The non-author read (a fresh session, no Lean run; rows 1018 to 1020 and 1019): HOLDS WITH CORRECTIONS, F1 to F9, all taken
The theorem's premises are exactly the reaches theorem's (binder by binder) and its conclusion is that theorem's with the bound
added; every script re-run byte-equal; logs EXIT=0, both error counts 0, hashes match. Nothing proved is touched.
- **F1 (LOW), taken.** KS3's evidence, mk_kj_steps.py's comparison, reads one string twice (as row 1017's F2). premises_same.py now
  has the pair (`cares`, and `cares-plain` and `a1` for rows 1021 and 1022), each against a NEAR MISS, the program's own value
  theorem (the same binders but the room's two): EQUAL, the control DIFFERS (1,294 against 1,406 characters).
- **F2 (LOW), an erratum of pinned text.** PREDICTIONS-STEPS-CARES's "each reaches a call that advances the index with no load on
  its path": label 5's call does not advance the index; its box is raised because its callee's is (label 6's d ≥ 1).
- **F3 (LOW), taken.** The order of pin and generator is shown by the generator's docstring (the pin's sha) and the build logs,
  not by a birth time (corrected above; the same in RESULTS-STEPS-CARES-PLAIN).
- **F4 (NOTE).** The 3 in 2,286 is `s3_refines_n`'s `t + 3` (the x86 run's three steps beyond the word run's); the page took it
  from earlier instances, so "none is worked out by hand" did not cover it.
- **F5 (NOTE).** C5's 0.764 is against the word-level bound (84,734), not KS3's x86 bound (84,737); and no run CAN repeat the worst
  cycle (a backslash before the zero ends the loop), not only none of the 88.
- **F6 (NOTE).** No Lean control reaches the FAULT-leaf arm, X-CALL, the return at label 10, the start's length word or D-STORE
  (as row 1017's F7, F8); `refusedK` of the real table is empty by `kj_labels`'s definition, stated by no theorem.
- **F7 (NOTE), taken.** The generated header said "the function writes no memory, so the value is its whole answer": true of the C
  source and the term, not a theorem about the x86 run. mk_kj_steps.py's header now says the bound "says nothing of the machine's
  memory besides", as the theorem's docstring does; mk_kv_steps.py and mk_ka1j_steps.py made from it again by their kit scripts;
  the three step files regenerated (the controls files byte-identical) and rebuilt: bf-1295, bf-1296, bf-1297 (EXIT=0, hashes
  match; each theorem one line lower).
- **F8 (NOTE).** PRICE-STEPS-CARES and 78404def's message call the census's control on unesc's log "unchanged": its tests-by-form
  line is regrouped (the old script named unesc's words), with the same total of 36.
- **F9 (NOTE).** bf-1279's footprint line is an import's (X86SvSteps.lean), not its target's (row 1019); no page relies on it.

## The follow-up read (READ2: rows 1021 to 1023 and the corrections above): HOLDS WITH CORRECTIONS, F10 to F16, all taken
- **F10 (LOW), taken.** The pages still cited the generator's self-comparison for KS3, KP3, KA3 and their "In one line": each now
  cites its premises_same.py pair.
- **F11 (LOW), taken.** A build of record by file runs the target with autoImplicit ON (the wrapper's file mode), though the
  library turns it off (lakefile.toml:27); bf-1289's red was such a name. bf-1298 built the nine c-ares step modules (the three step
  files, their controls and closed calls) as LIBRARY modules, autoImplicit off: EXIT=0, err 0, at c459027f's text.
- **F12 (LOW)**, on RESULTS-STEPS-CARES-A1 (its erratum there). **F13 (NOTE)**, on RESULTS-STEPS-CARES-PLAIN (its note there).
- **F14 (LOW), taken.** READ's F4 (the 3 of the x86 bound is `s3_refines_n`'s `t + 3`) and F5 (C5's ratios are against the word
  bound: rows 1021 and 1022's 0.774 and 0.762 too) hold for rows 1021 and 1022 as for this row; F6 (no Lean control reaches the
  FAULT-leaf arm) holds for row 1022 (the plain term has no FAULT leaf).
- **F15 (LOW), taken before any push.** Three price pages (this row's, -PLAIN, -A1) named the seat kit's dated folder; reworded to
  a role. The words stay in their first commits; the landing's rewrite (row 1015) must carry a rule for the kit-folder form.
- **F16 (NOTE).** cares_plain_claims.py's docstring (pinned at ceb71718, not edited) says "those five" for its six changes; two of
  C5's report counters read raw cells (the plain term reads the low 8 bits); no figure moves.
