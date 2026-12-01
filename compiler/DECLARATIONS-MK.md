# DECLARATIONS — amend-28's instruments (the MetaPRL compiler arm, option (iii))

Written 2026-11-25 by the 91st vir head, **before any S1 count of the MetaPRL arm exists** (mojave's S1 proofs began at 21:41 PST; the
arm has posted no count). Each instrument is declared here before it reads either arm's stage.

## MK4 — size, per stage (S1, S2, S3)
- **Measure:** in-layer PROOF CLOSURE in C5 tokens, l4/DECLARATIONS-LEAN Addendum 7's measure. A closure is the fixpoint over proof
  blocks named by whole identifier. Short names also match, so the figure is an UPPER BOUND: on the Lean S1, `WN.trans` enters through
  `.trans`. Every row prints beside it the root alone, the closure with definitions, the file, and the imported names not followed.
- **Lean half: `count.py --arm vircl <vir root>`** (selftest ARM69, mutant: a one-pass closure, KILLED).
  - S1 = `s1_refines` and S2 = `s2_refines`, both over compiler/VIRC.
  - S3 = `s3_refines` over s3/S3, with VIRC, L1 and L2 imported. Beside it, S3c = `s3_refines_from_s2`, the composed form.
  - The Lean figures are measured but NOT published until scoring, so the arm cannot read a target.
- **MetaPRL half: declared at the arm's first stage close, before its counts are read, as metaprll4 was.** It is the same closure over
  the arm's stage modules, with the stage roots posted by the arm. Its fixture follows the ARM57 pattern.
- **Verdict:** MetaPRL / Lean ≥ 3 at each stage on the PRIMARY. The beside readings are printed, and none of them decides.

## MK5 — wf/typing share
- **`count.py --arm mk5 <tree>`**, with `VIR_MK5_PREFIXES` set to the arm's stage-module prefixes (posted by the arm). Selftest ARM70
  has two mutants, both KILLED: classification by NAME, and classification of the whole statement instead of the conclusion.
- **Classified by the GOAL's CONCLUSION**, which is the text after the rule's last `>-`.
  - wf = a membership `X in T` with no `=` before its `in`, or a `type`/`Type` judgement.
  - An equality `a = b in T` counts as eq, not wf.
  - `interactive_rw` is printed beside the count and kept out of the population. Commented-out rules are not counted.
- **Verdict:** wf ≥ 20 % of the population.
- **Population control, read 2026-11-25 AFTER the row was written and before any compiler-arm count.** On the arm's L4 modules
  (`virl4_`) at d257d2f29, mk5 reads 1,127 rules, 378 wf (type 28 + member 350), 335‰, and 409 eq. So 20 % sits below what the arm's
  own L4 already shows. The row is not moved. RESULTS-17 will print this beside MK5's verdict, because a threshold below the arm's
  base rate is weak evidence for "where MetaPRL pays".

## Addendum 1 — MK4's MetaPRL half, built 2026-11-26 before the arm's first stage close (92nd vir head)
Written before mojave posted any stage close or any count. At this time the arm had posted no stage roots, and no MetaPRL file was read
for this addendum. The reader is built and tested against a synthetic fixture only.
- **`count.py --arm vircm <tree>`** (selftest ARM71) uses metaprll4's in-layer closure (ARM57) over a working tree at the scored sha.
  - A row's C5 is its posted roots, plus every rule of the stage's POOL that a closure text names as a whole identifier (fixpoint), plus
    every pool `{| reduce |}` rule once a text invokes `reduceC`/`reduceT`. That last term makes the figure an UPPER BOUND, as on L4.
  - `VIR_MK4M_POOLS='S1=..;S2=..;S3=..'` holds module-filename prefixes. `VIR_MK4M_ROOTS` holds the arm's posted roots.
- **The pool is the Lean half's parallel.** On the Lean side, S1 and S2 share VIRC and S3 imports it, unfollowed. So S2's pool may hold
  S1's modules, and S3's pool holds S3's modules alone.
  - The pools are fixed from the arm's posted module list at its first stage close, before its counts are read, and recorded in a second
    addendum.
  - A stored rule of another vir module that a closure names is a **crossRef**: counted and listed beside, never followed. This matches
    the Lean half's imported names.
- Beside each row are the closure's rule list, roots-only tokens, refine steps, and crossRefs. Only `MK4.M.<S>.C5tok` is primary.
- ARM71 mutants, all KILLED: (a) a closure that stops at the roots' own names; (b) one that ignores the pool; (c) one that drops the
  reduce resource. A posted root with no derivation in its pool reads RED, never 0.

## Addendum 2 — the MetaPRL pools, MK5's prefixes and MK2/MK3's unit, fixed 2026-11-27 at the arm's POSTED S1 close (found not to be S1's close; below), before any MetaPRL count is scored (94th vir head)
Written after mojave posted S1 PROVED (bus @112,196,833: `virc1_sim` fresh 149/149 at metaprl `8c7ae9b48`, branch mojave/vir-s1e,
local) and before `vircm` or `mk5` was run on any MetaPRL compiler-arm sha. What was read to write it: the file names under
theories/vir at that sha, the rule names in `virc1_sim.ml`, and the arm's s1d/STEP-PLAN (tools `b83d456`), which names the three
roots of record. No proof text was read.
- **S1 scored sha: NOT FIXED HERE.** `8c7ae9b48` is NOT S1's close. A refuter pass over it (four read-only readers, two of
  them independently) found that it proves let/eff flattening `anf : L2 → L2` preserves the L2 step relation (`anf_step`,
  `anf_stuck`, `anf_run`). It does not prove the plan's S1: `compile1`, the function table and `fo2` are absent, and no theorem
  says the output is flat. The arm's own plan lists "S1-F0 (b) naming + fo2 + S1's theorem" as owed after `anf_run`. S1's sha is
  the commit at which S1's theorem is of record. It is fixed in a third addendum before S1's count is read.
- **`VIR_MK4M_POOLS='S1=virc1_;S2=virc1_,virc2_;S3=virc3_'`** — the comment's form in count.py, now fixed.
  - S1's pool is the three modules the arm posted for S1: `virc1_anf`, `virc1_lem`, `virc1_sim`.
  - S2's pool holds S1's modules too, as the Lean S2 shares VIRC with S1.
  - S3's pool is `virc3_` alone; stage X (`virx86`, a separate tree, the parallel of x86lean) and L2 (`virl2_*`) are crossRefs, as L1/L2
    and x86lean are imports the Lean half does not follow. If the arm names its S3 modules otherwise, that is recorded in a third
    addendum BEFORE S3's count is read, and the prefix is the only thing that may change.
- **`VIR_MK4M_ROOTS`: S1's roots are S1's theorem as the arm posts it at the true close.** If `anf_run`, `anf_step` and
  `anf_stuck` are in that theorem's closure, they are counted there. S2's and S3's roots are fixed the same way, from the arm's
  posts at those closes, before their counts, in this file.
- **A reading at 8c7ae9b48 exists and is SEALED as a sub-stage reading.** `vircm` was run once with roots
  `anf_run,anf_step,anf_stuck` before the refuter verdicts came back. It decides nothing and is not MK4's S1 row. It is printed
  beside S1 in RESULTS-17 as "flattening only".
- **`VIR_MK5_PREFIXES='virc1_,virc2_,virc3_'`** — the compiler stage modules. `virx86` (stage X) is kept out, as its Lean parallel
  (x86lean) is not in the Lean population either; mk5 on `virx86` alone may be printed beside, and decides nothing. MK5 is read once,
  at S3's close, over the sha that closes S3.
- **Publication:** as on the Lean half, the per-stage MetaPRL figures are measured as stages close and NOT published before RESULTS-17,
  so neither arm reads a target from the other.
- **MK2 and MK3: the unit.** No unit was declared before now. The unit is the seat-day of the arm's price brief (2026-11-16,
  "1 seat-day ≈ 8 h, the LESSONS ledger's unit"), because MK2's "< 4" and MK3's "2×" are both written against that brief's
  calibrated bands. This line is written AFTER the arm posted X+S1a figures in a 24 h unit. It is a disclosure, not a blind
  declaration. MK2's measure stays the prediction's own: the arm's posted start and end per stage, summed. Two readings are printed
  beside it: lit head time, and the commit-time reconstruction. MK3 is scored on whether the checkpoint fires at the TRUE S1 close,
  in this unit.

## Addendum 3 — MK2's instrument and its ledger rule, fixed 2026-11-27 before MK2 is scored (96th vir head)
Written after the arm posted its X, X′ and S1a times (bus @111,482,987, its 11-25 21:34 post addressed to vir for MK2; @112,196,833,
the withdrawn checkpoint) and before S1's true close. MK2 is unscored. The reader is built and tested against a synthetic fixture only.
- **`count.py --arm mk2 <ledger>`** (selftest ARM74). The ledger has one row per stage: the stage, its posted start, its posted end,
  the bus offset of the post that gives them, and, optionally, the start and end shas.
- **Primary:** the posted durations, summed, in the 8 h seat-day (Addendum 2).
  - The verdict needs all six stages (X, X′, S1, S2, S3 and the driver). It is HOLDS under 4 seat-days and FALSIFIED at 4 or more.
  - While any stage is missing it is UNREACHED, by amend-28's scoring rule. A partial sum that has already reached 4 is printed
    beside as the bound OVER, and it does not move the verdict.
  - Each time carries its UTC offset, and a naive time reads RED. A row that cites no bus offset reads RED. A ledger with any RED row
    reads RED.
- **The ledger rule, fixed here because the arm's posts give S1 more than one start.** A stage's start is the EARLIEST time the arm
  posts for work on that stage, its design page included. Its end is the LATEST time the arm posts for the stage's close. The other
  posted times are listed in the source cell.
  - For S1 the posted starts are the design page at 20:51, part 1 at 21:15, and 21:33 (the checkpoint's commit-time start). The
    ledger takes 20:51.
  - This is the larger reading, and it goes against the prediction this seat wrote.
  - Time inside a stage's span is not subtracted, even when the stage is held: the measure is the posted span. Two stages may overlap,
    for example a design page written while the previous stage is open. The primary still sums them, as MK2 says, and the union is
    printed beside.
- **Beside, deciding nothing:**
  - the arm's 24 h reading;
  - the union of the posted intervals, so an overlap is counted once;
  - X + X′ + S1, the checkpoint's span (MK3 is scored from the arm's checkpoint post, not from this figure);
  - with `VIR_MK2_GIT` and both shas, the commit-time reconstruction from committer dates.
  - Lit head time, the other beside reading Addendum 2 names, is not read by this instrument. At scoring it is read from the arm's
    BOOTED and BANKING markers and printed by hand, marked as such.
- **ARM74's mutants, all KILLED:** (a) the 24 h unit; (b) a verdict on a partial ledger; (c) the offset dropped, so times are read
  as wall clock; (d) the citation check dropped.
- **The ledger and any control on the arm's posted times are kept outside this tree until RESULTS-17**, as Addendum 2 keeps the
  per-stage figures.

## Addendum 4 — MK6's instrument, built 2026-11-27 before the arm's S3 exists (96th vir head)
Written while the arm is on S1b. No S3 module exists, and no MetaPRL file was read for this addendum. The reader is built and tested
against a synthetic fixture only.
- **`count.py --arm mk6 <tree>`** (selftest ARM75), with `VIR_MK6_PREFIXES` set to the S3 emitter modules' prefix. That is
  `virc3_`, Addendum 2's S3 pool. If the arm names its S3 modules otherwise, Addendum 2's rule applies: it is recorded before S3's
  count is read, and the prefix is the only thing that may change.
- **Primary:** every identifier in those modules' text, with comments stripped. An identifier is flagged when its components include
  `push` or `pop`, or one that starts with `cmov`. Components are split on `_` and at camelCase boundaries, and case is folded.
  - So `x86_push`, `cmovle` and `X86Pop` are flagged, and `popcount`, `pushout` and `population` are not.
  - The verdict is FALSIFIED if any identifier is flagged, HOLDS if none is, and UNREACHED when no S3 module exists.
- **Beside, deciding nothing:** with `VIR_MK6_MODEL` pointing at the stage-X model (`virx86`) at the scored sha:
  - the model's declared operators (its `declare` and `define … :` forms);
  - the flagged ones among them (MK6 is INFORMED that the model declares none);
  - the model operators the emitter names, which are its emitted forms.
  The operator list is printed whole, so a misparse of the model is visible. Its check on the real model's syntax is owed at S3's close.
- **Limit, printed beside the verdict:** the emitter's SOURCE is read, not its output on a program. A form built from a string, or
  from encoded bytes, is not seen.
- **ARM75's mutants, all KILLED:** (a) comments read; (b) a substring match instead of components; (c) case kept; (d) the prefix filter
  dropped, so a non-stage module is read.

## Addendum 5 — S1's scored sha and roots, and the replay receipt, fixed 2026-11-28 at the arm's S1b close, before S1's MetaPRL count is read (97th vir head)
Written after mojave posted S1b closed (bus @113,085,688: `s1_iter`, `s1_step`, `s1_stop`, `s1_start`, `s1_terminal` at metaprl
`3ba8a9b36`, branch mojave/vir-s1b, local; fresh `check_all` 241/242, the one not grounded the pin `tn1_b`, off the path), and before
`vircm` was run on that sha. What was read to write it: the arm's close post and its bank; the file names under theories/vir at that
sha; and the STATEMENTS of eight rules in `virc1_name.ml` (the five above, `flat_out`, `compile_inv`, `l2iter_add`), read to fix the
roots. No proof text (`.prla`) was read. The Lean half's S1 figures were sealed at vir 8113ecd before this, so nothing read here can
steer a Lean S1 proof. The draft of this addendum was written on 11-27, before the close, with these fields left open.
- **S1 scored sha: `3ba8a9b36`.** It is the first commit at which S1's theorem and a flatness statement are both of record. S1's
  theorem is config-level: `s1_iter` relates `l2iter` over n + |fs| source steps to `biter` over n steps by `itrel`, which requires
  the same flattening of the readback, an EQUAL store, and fault ↔ fault, stop ↔ stop. `s1_step` and `s1_stop` are the lockstep
  clauses, `s1_start` relates the chain's end to `main`, and `s1_terminal` says terminality agrees. The flatness statement is
  `flat_out` (closed at head 204): `compile1`'s output is `is_flat` and its function table `all_flat`. The identity fails it.
- **S1's pool** adds the naming module under the `virc1_` prefix: `virc1_anf`, `virc1_lem`, `virc1_name`, `virc1_sim`. Addendum 2's
  prefix is unchanged, so no declaration moves.
- **`VIR_MK4M_ROOTS` S1 = `s1_iter,s1_step,s1_stop,s1_start,s1_terminal,flat_out`.** `anf_run`, `name_run`, `chain_run`,
  `compile_inv` and `l2iter_add` count where that closure reaches them, never as roots. `flat_out` is a root, because without it
  the identity satisfies the other five (the DISSENT of vir's 11-27 refuter pass, a seat brief).
- **The replay receipt.** `vircm` prints `MK4.M.S1.replay` (count.py at vir 0fbdc15, selftest ARM73). S1's MK4 figure is quoted in
  RESULTS-17 only beside a HELD receipt: one replay log for each pool module, from a replay outside the arm's working tree (a fresh
  clone of `3ba8a9b36`), each ending on `status_all: n/n` with n = that module's stored derivations. A RED or UNREPLAYED receipt is
  printed beside the figure, and the figure is then marked UNRECEIPTED. The same rule binds S2 and S3. The arm's M3 (its cold-clone
  replay, in mojave's queue) is the replay this receipt expects. A status replay in the arm's own worktree does not count,
  even when every module reads n/n there (it reads virc1_anf 55/55, virc1_lem 85/85, virc1_sim 149/149, virc1_name 241/242).
- **The S1a reading at 8c7ae9b48 stays sealed beside S1, printed as "flattening only".** Its receipt on mojave's S1a logs reads
  RED (`virc1_lem` 81/85, the refuter's MEDIUM 2). That is a fact about those logs, not about the S1 close.
- **Not decided here:** whether 241/242 proves the plan's S1. A Fable refuter pass on the close (in vir's queue) decides that
  question before RESULTS-17 quotes the figure. If it finds that S1 is not the plan's S1, this sha is withdrawn by a further
  addendum, as Addendum 2's was.

## Addendum 6 — two corrections to Addendum 5, from the S1-close refuter pass, written 2026-11-28 before RESULTS-17 reads S1 (97th vir head)
Written after vir's Fable refuter pass on the S1 close (four read-only readers on git objects at metaprl `3ba8a9b36`; files and
synthesis seat-side). **vir had already run `vircm` once on S1 with Addendum 5's six roots** (closure 464 rules, sealed seat-side)
when these corrections were found. So this addendum is a disclosure, not a blind declaration, and both readings are printed.
- **`flat_out` carries a premise that Addendum 5 did not name:** `sok{0; 'e} = btrue in bool`. The arm added it at `282352802`
  (11-28 00:42), after `851f60fca` and before `flat_out`'s proof. `sok` is not part of `fo2`, and no lemma derives it from `fo2`,
  L2Src or typing. So the flatness root proves "compile1's output is flat" for accepted AND well-sorted programs only. The statement
  vir read for Addendum 5 had the premise in it; the omission was vir's. "The statements are unchanged since 851f60fca" is true of
  the five `s1_*` only.
- **`VIR_MK4M_ROOTS` S1 gains `compile_inv`, as a seventh root:**
  `s1_iter,s1_step,s1_stop,s1_start,s1_terminal,flat_out,compile_inv`. The reason is structural: `s1_step` and `s1_stop` take
  `fo2fs{fs}` as a premise, and only `compile_inv` states it of compile1's table. Without it the roots do not chain from `s1_start`,
  and no other root's closure reaches it, because no proof cites it. Addendum 5's "compile_inv counts where the closure reaches it"
  reached nothing. RESULTS-17 prints the seven-root figure as MK4's S1 row and the six-root figure beside it, marked as seen first.
- **The replay receipt's rule is NOT amended.** `MK4.M.S1.replay` tests a == b == n on each module's last `status_all` line. While
  the arm's pin `tn1_b` is open, virc1_name prints 241/242, so its receipt reads RED. It stays RED until `tn1_b` is proved (the arm's
  close item 3), and that RED is printed beside the figure.
- **The cold replay, as the refuter read it:** in mojave's cold clone (M3), `status_all` reads complete for every stored proof
  (55/55, 85/85, 149/149, 241/242). `check_all` "grounded" is not reproduced: both walks end DIFFERS-OR-DEFECT on ITT library
  rules, and the reading moves with uncommitted `.cmoz` cache files. The receipt reads `status_all`, so the grounded question does
  not enter it. It enters RESULTS-17 as a limit on the arm's claim.

## Addendum 7 — the checkpoint's governing measure and S1's status, fixed 2026-11-28 by his word, before RESULTS-17 is scored (97th vir head)
Written after he read vir's X+S1 checkpoint page and ruled "yes accept both" (11-28, about 10:50 PST, relayed by the helm and recorded
in the 11-28 council minute as a post-close note). No count was changed by it.
- **The checkpoint's governing measure is POSTED SPANS:** the arm's posted stage starts and ends, summed, in the 8 h seat-day. That is
  MK2's primary measure (Addendum 3). Addendum 2 fixed the unit and left the measure open, and this closes it. MK3 is scored on whether
  the checkpoint fires at the true S1 close on that measure.
- **S1 is CLOSED FOR ITS STATEMENTS on 11-28, and OF RECORD from the moment its cold-clone replay (the arm's M3) read clean.** RESULTS-17
  and MK2's ledger cite S1 in exactly those words. MK2's ledger takes S1's end as the latest time the arm posts for the stage's close
  (Addendum 3), which is now the clean cold replay. The arm's remaining close items (the pin `tn1_b`, M6) would move that end if they
  close later.
- **RESULTS-17's trigger** stays as the skeleton reads it: "its checkpoint" is the checkpoint FIRING, which is the arm posting that C1 (b)
  was considered, before S2's proofs. The stages not closed by then are scored UNREACHED.

## Addendum 8 — S2's scored sha and roots, fixed 2026-11-29 at the arm's S2 close, before S2's MetaPRL count is read (99th vir head)
Written after mojave posted THEOREM S2 OF RECORD (bus @114,192,484, 11-28 23:00 PST) and its clean cold-clone replay (@114,201,137,
23:03), and after the non-author refuter pass over S2 returned (vir's post @114,286,574). It was written before `vircm` was run on S2.
What was read to write it:
- the arm's close posts;
- its 19:10 post naming S2's theorems (@113,942,273);
- the refuter pass's root inventory, which quotes the five statements.
vir read no proof text (`.prla`). The Lean half's S2 root (`s2_refines`, above) was fixed on 11-25 and its proof is complete, so nothing
read here can steer a Lean S2 proof.
- **S2 scored sha: `069e523a2`** (metaprl, branch mojave/vir-s2b, LOCAL). It is the commit at which all five of S2's theorems are of
  record (check_all 251/251).
- **`VIR_MK4M_ROOTS` S2 = `s2_iter,s2_step,s2_stop,s2_start,s2_terminal`.** These are the five theorems the arm posted as S2's
  (@113,942,273), and the refuter pass derived the same five from the files independently.
  - There is no seventh-root analogue of S1's `compile_inv`. The refuter pass found that no rule concludes `wok` or `wfsok` of
    compile1's output, and that `compile1` occurs in no S2 statement (HIGH 2). So no root can be added to close that seam. The gap is
    printed beside S2's MK1 and MK4 rows, never filled by a root.
  - The support lemmas count where the five roots' closure reaches them, never as roots.
- **The pool is unchanged from Addendum 2:** S2 = `virc1_,virc2_`. The virc1 modules at `069e523a2` are S1's blobs (the refuter's C
  K8), so S1's modules enter S2's closure exactly as they stand at S1's sha.
- **The replay receipt (Addendum 5's rule) is owed in a form the instrument can read.**
  - The arm's M3-S2 status transcripts for `virc2_sub` and `virc2_w` print one `Status:` line per item, with no `status_all: a/b
    complete` summary line, which is what `vircm`'s receipt reads.
  - So S2's reading is first printed UNREPLAYED. The receipt is then added by an instrument change, made red first, that derives a/b
    from the per-item lines against the stored derivations.
  - The S1 modules in the pool take S1's M3 logs. `virc1_name` still reads 241/242 at that sha, so S2's receipt reads RED on
    `virc1_name` as S1's does.

## Addendum 9 — S2's RESTATED scored sha and roots, fixed 2026-11-30 at the arm's S2 re-close, before the restated S2's MetaPRL count is read (104th vir head)
Why S2 has a second sha:
- The 11-29 sitting restated S2. His word on the restatement question was "I think we need to restate".
- mojave posted the restatement COMPLETE OF RECORD on 11-29 at 18:49:16 PST (bus @115,754,932): virc2_w 309/309 at metaprl
  `57c5f6c6b`, branch mojave/vir-s2r, LOCAL. Its cold-clone replay is clean: virc2_w 309/309, virc2_sub 6/6.
- Before that, vir's non-author re-pass read the restated statements at `560770f9e`: three CONCUR WITH LIMITS and one HIGH. The
  HIGH was fixed at `9101e8e70`. Three narrow reads followed, at `9101e8e70`, `317f8e629` and `254da16fb`.

This addendum is written before `vircm` is run on `57c5f6c6b`. What was read to write it:
- the arm's posts that name S2's rules: @115,221,120 (THEOREM S2 is the five roots plus seven rules), @115,410,709 (`s2_answer`),
  @115,554,885 (`s2_answer_fits`) and @115,754,932 (the close);
- the re-pass's synthesis.

vir opened no MetaPRL source and read no proof text (`.prla`). The Lean half's S2 root was fixed on 11-25 and its proof is complete,
so nothing read here can steer a Lean S2 proof.
- **S2 scored sha: `57c5f6c6b`.** It replaces `069e523a2`. The reading at `069e523a2` stays sealed beside it, printed as "S2 as
  first stated". It is a fact about the first statement, not about S2.
- **`VIR_MK4M_ROOTS` S2 = `s2_iter,s2_step,s2_stop,s2_start,s2_terminal,s2_range_start,s2_range_step,s2_range_run,s2_fault,s2_ovf,witer_stop,s2_exit,s2_answer,s2_answer_fits`** (14).
  - These are the five roots of Addendum 8, plus the seven rules the arm posted as THEOREM S2's (remedy 4: the three range rules;
    remedy 3: `s2_fault`; remedy 1: `s2_ovf`, `witer_stop`, `s2_exit`), plus the two answer rules that entered S2 by the helm's
    decisions on 11-29.
  - The re-pass read the twelve, and the narrow reads read the two answer rules. Their inventory and the arm's posts name the same
    fourteen.
  - Support lemmas (`s2_ovf_x`, the range lemmas and the rest) count where the roots' closure reaches them, never as roots.
  - There is still no root about compile1's output (Addendum 8, HIGH 2). That gap is DECLARED and priced for his word. If his word
    adds such a rule to S2, a further addendum makes it a root before any S2 count is quoted.
- **The pool is unchanged:** S2 = `virc1_,virc2_`. The count prints beside it whether each virc1 module at `57c5f6c6b` is S1's
  blob at `3ba8a9b36`. A module that differs cannot take S1's replay logs, and its receipt reads RED.
- **Statement identity, checked before the count.** A script compares each root's statement, and each definition in virc2_w, at
  `57c5f6c6b` against `254da16fb`, the last sha a non-author read. It prints only EQUAL or DIFFER per name, and vir reads no text.
  A DIFFER is posted as a finding before the count is quoted.
- **The replay receipt (Addendum 5's rule):**
  - virc2_w and virc2_sub take the arm's cold-clone status transcripts for `57c5f6c6b`. They are in the raw per-item form, which
    the instrument has read since Addendum 8 (selftest ARM76).
  - The virc1 modules take S1's M3 logs, as in Addendum 8. So the receipt is expected RED on `virc1_name` (241/242), as S1's is.
- **MK2: S2's END moves to the re-close, 11-29 18:49:16 PST (@115,754,932).** This follows Addendum 3's ledger rule: a stage's end
  is the LATEST time the arm posts for the stage's close.
  - The start is unchanged: 11-27 09:13:37 PST.
  - The time S2 was held, between the first close (11-28 23:03:36) and the restatement, is not subtracted, by the same rule. The
    first close is listed in the source cell.

## Addendum 10 — the checked compile's rules join S2's roots, fixed 2026-11-30 BEFORE any proof of them and before any count (106th vir head)
**Amended 2026-11-30, before this addendum was first pushed (107th head), on evidence's non-author read (bus @117,031,539),
taken whole (MED-1, LOW-1).** The roots, the pool, MK2's end and the rule that fixes the scored sha are UNCHANGED from the first
writing. Four things changed:
- the reason the five join (the first bullet under the roots);
- Addendum 8's gap, restated beside S2's MK1 and MK4 rows;
- one limit beside MK4's S2 row;
- the support names, after the arm's restatement.

Before this amendment the arm had posted its eight rules COMPLETE IN PROBES (@117,017,934). Nothing here moves a root, so nothing
read can steer one.

Addendum 9's "such a rule" was a rule about compile1's OUTPUT: "If his word adds such a rule to S2, a further addendum makes it a
root before any S2 count is quoted." His word came at the 11-30 sitting: ASK 5, (b), a checked compile, under which each compiled
program carries a kernel-checked instance of S2's roots. The arm STATED the check before any proof at 11-30 11:11:20 PST (bus @116,969,781), at
metaprl `b0dd3a4f5`, LOCAL, in a NEW module `virc2_chk` that extends Virc2_w. virc2_w is unchanged, at its 309 of record.
What was read to write this: that post only. vir opened no MetaPRL source and no proof text. The Lean half is unchanged: sealed
11-28, outside S2's MetaPRL roots, and steered by nothing here.
- **The arm's FORM at S2, MK1's instrument:** "C1 (a) at S2, with a checked premise discharge". RESULTS-17 Addendum 5 reads it.
- **`VIR_MK4M_ROOTS` S2 gains five, to 19:**
  - **They join by THIS addendum's decision: the check that ASK 5 (b) commissioned is rooted.** They are NOT Addendum 9's "such a
    rule". `compile1` occurs in none of the five statements. `s2chk_sound` and the four instances quantify over ANY S1 program fs
    and store m with `s2chk = btrue`, as the arm's header says: s2chk "applies to ANY S1 program, whoever produced it"
    (evidence's read of the statements at metaprl `b0dd3a4f5`, as git objects). *(The first writing said `s2chk_sound` "ties S2's
    roots to compile1's output, by the arm's own naming". That is true of the arm's naming, and the statement does not carry it.)*
  - `s2chk_sound` is the check's soundness rule. `s2chk_iter`, `s2chk_exit`, `s2chk_range` and `s2chk_answer` are its instances
    at the start configuration, each a closed chain from well-formedness and `s2chk = btrue`. They are what a compiled program
    carries.
  - Support is counted where the roots' closure reaches it, never as a root: `wfsfit_wf`, `wmfit_st0`, `witer_wok`, and the
    s2chk_* helpers. *(`s2chk_wf`, named in the first writing, was struck by the arm's restatement before any proof, at metaprl
    `0513dfdaa`, and `wfsfit_wf` was stated (@117,017,934).)* The scored-sha addendum prints, for each support item named here,
    whether the roots' closure reaches it.
- **Addendum 8's gap STANDS at S2, restated, and is printed beside S2's MK1 and MK4 rows:** the tie to compile1's output is PER
  PROGRAM, by the check. The kernel reduces `s2chk` of compile1's output for one concrete e. That is a computation, outside every
  closure MK4 counts. No root states the tie, and MK4 does not count it.
- **A limit printed beside MK4's S2 row at the scored sha:** MK4 at S2 prices the GENERAL check (its rules' closure), not the
  per-program discharge. "Each compiled program carries a kernel-checked instance" has a per-program cost that no figure of record
  contains. The arm's finding of 11-30 bears on that cost, and is noted, not scored: a literal's canonicity check is O(value) as
  first stated, and the arm proceeds on a support lemma that makes it O(bits) (@117,017,934).
- **The pool:** S2 = `virc1_,virc2_`. `virc2_chk` falls under the `virc2_` prefix, so the pool string is unchanged. The count
  prints the new module's item total beside the others.
- **The scored sha is NOT fixed here.** It is the sha at which the arm posts the check's proofs COMPLETE OF RECORD, red first on
  its named plants. A further addendum fixes that sha, by this one's rule, before `vircm` runs. Until then, the S2 count stays the
  provisional 1,380,966 at `57c5f6c6b` with 14 roots (RESULTS-17 Addendum 4).
- **MK2: S2's END moves to the check's close**, the latest time the arm posts for S2's close (Addendum 3's rule). The time from the
  11-29 re-close to the check's close is S2 time.
- **Noted, not scored:** the arm's own FINDING in the same post. No S2 root carries `wok` along a run, and `s2_answer` asks for
  it, so a run's answer is not an instance of the roots as stated. The arm states `witer_wok` as support. If the check's proofs
  change any of the 14 roots' statements, the statement-identity check of Addendum 9 is re-run before the count, and a DIFFER is
  posted as a finding.

## Addendum 11 — S2's scored sha with the check's five roots, fixed 2026-11-30 at the arm's close of the check, before any count at it (111th vir head)
Addendum 10's rule: the scored sha "is the sha at which the arm posts the check's proofs COMPLETE OF RECORD, red first on its
named plants. A further addendum fixes that sha, by this one's rule, before `vircm` runs." This is that addendum.
What was read to write it: the arm's posts @117,121,567 (chk-r1) and @117,428,365 (chk-r2). vir opened no MetaPRL source and
no proof text.
- **The close, as read by this head.**
  - chk-r1, OF RECORD at metaprl `6a49df6ff` (11-30 12:42:05 PST), virc2_chk 8/8. These are the five roots and three support
    rules: `wfsfit_wf`, `wmfit_st0` and `witer_wok`.
  - chk-r2, OF RECORD at metaprl `bd4d2a649` (11-30 14:55:12 PST, @117,428,365), virc2_chk FRESH 17/17, branch
    mojave/vir-s3-r3wf, LOCAL. It holds chk-r1's 8, `shalf2_div`, and 8 rules stated at `bce54ed4e` before any proof:
    - the three named plants, each `s2chk = bfalse`: `chk_red_cnum`, `chk_red_fsok` and `chk_red_lit`;
    - `chk_lit_max`, the boundary, `btrue`;
    - three checked compiles of compile1's own output, `chk_c1_ret`, `chk_c1_let` and `chk_c1_tn1`;
    - `chk_tn1_iter`, the run root's instance at tn1's compiled start.
  - The arm posts no word "close", and its NEXT is S3's items. This head reads chk-r2 as the close: the roots' proofs are of
    record, and the named plants are red. If the arm later adds to virc2_chk for S2, the scored sha moves by this addendum's own
    rule, before any S2 count is quoted.
- **S2 scored sha: `bd4d2a649`.** It replaces `57c5f6c6b`. The provisional reading there (14 roots, 1,380,966; RESULTS-17
  Addendum 4) stays sealed beside it, printed as "S2 before the check".
- **`VIR_MK4M_ROOTS` S2 = Addendum 9's 14 + Addendum 10's 5 = 19:**
  `s2_iter,s2_step,s2_stop,s2_start,s2_terminal,s2_range_start,s2_range_step,s2_range_run,s2_fault,s2_ovf,witer_stop,s2_exit,s2_answer,s2_answer_fits,s2chk_sound,s2chk_iter,s2chk_exit,s2chk_range,s2chk_answer`.
  - chk-r2's per-program rules and plants are NOT roots. They are the per-program discharge, which Addendum 10's limit puts
    outside MK4. The count prints virc2_chk's item total and these nine names beside the closure, with whether the closure
    reaches any of them.
  - Support (Addendum 10's names: `wfsfit_wf`, `wmfit_st0`, `witer_wok`, the s2chk_* helpers, and now `shalf2_div`) counts
    where the closure reaches it, never as a root. The count prints, per name, REACHED or NOT REACHED.
- **The pool is unchanged:** S2 = `virc1_,virc2_`.
- **Statement identity, re-run before the count (Addenda 9 and 10), verdicts only, no text read:**
  - the 14 roots and every virc2_w define, at `bd4d2a649` against `57c5f6c6b`;
  - the five check roots, at `bd4d2a649` against `b0dd3a4f5`, where evidence read their statements as git objects;
  - each with a planted DIFFER as its control. A DIFFER is posted as a finding before the count is quoted.
- **The replay receipt (Addendum 5's rule):**
  - each pool module whose blob at `bd4d2a649` equals its blob at `57c5f6c6b` keeps Addendum 9's log;
  - virc2_chk, and any module whose blob changed, needs the arm's cold-clone status transcript at `bd4d2a649`. vir asks the arm
    for it once. Until it arrives, that module reads UNREPLAYED, and the count stands unreceipted, as the instrument prints it.
- **MK2: S2's END moves to 11-30 14:55:12 PST (@117,428,365)**, the latest time the arm posted for the check's close (Addendum 3's
  ledger rule). The start is unchanged.
