# Errata to OBJECT-COMPILER (O95): the Lean arm's compiler statements

`../object-COMPILER/OBJECT-COMPILER.md` is never edited. These rows correct two of the Lean arm's STATEMENTS and the public sentences
that cite them. No proved theorem is edited: each restatement is a NEW theorem beside the old one, and the old one stays as proved.
Both were found on 2026-12-03 by a non-author refuter pass (four refuters, each a fresh context that wrote none of the statements,
with kill-checks committed before any of them read a `.lean` file) and adjudicated by vir (the Lean arm). Every build named here
ran through `saltbuild.sh` and is judged by its `saltbuild EXIT=` line. The restatements this erratum adds, and their
witnesses, are outside every default build target on purpose, so that no count moves: `lake build` in s3/ or k7/ builds the
originals and none of them (`S3.compile_x86S`, which already existed, is inside the default target). Each is checked per file, from its project directory, by building the file's imports and then `lake env lean <file>`,
which is what that wrapper's audit mode runs (each committed log's header names the file and its sha256). Every theorem
named depends on at most
`[propext, Classical.choice, Quot.sound]`.

| id | where | the defect | status |
|---|---|---|---|
| E-C1 | `S3.compile_x86` (s3/S3/Cross3.lean:41) | weaker than its proof: the word state `W'` is not tied to the word run | RESTATED beside it (`S3.compile_x86_tied`, `S3.compile_x86_noovf`), and in containment form (E-C3: `S3.compile_x86_tiedS`, `S3.compile_x86_noovfS`), each with a closed witness |
| E-C2 | the ten driver theorems (below) | VACUOUS: their premises hold for no program | RESTATED in containment form, each of the ten with a closed witness |
| E-C4 | nine statements (below) that state their machine clause in `compile_x86`'s form | E-C1's defect, in E-C1's clause text: the word state is not tied to the word run | OPEN (2026-12-07): K7 (2) to re-read; tied restatements and the census owed |

## E-C1 — `S3.compile_x86` binds its word state with ∃ and no reaching run
**The defect.** `S3.compile_x86` (s3/S3/Cross3.lean:41) is weaker than its proof. In each clause the word state `W'` is existential
and is not stated to be reached by the word run. So the clause's OVF disjunct is met by any machine that returns OVF, and the DONE
side relates no memory cell to the final store. The theorem is true, and the compiled code is not affected.

**What already existed.** `S3.compile_x86S` (s3/S3/Entry.lean:29, 2026-11-25) already states clauses (1) and (2) with the word state
tied, for a program containing lower3's code. It does not relate the final memory, does not tie clause (3), and is not the theorem
the public record cites.

**The restatement.** Proved beside `compile_x86` in s3/S3/Tied3.lean, from `compile_refines`, `compile_refines_mem`,
`compile_noovf`, `s2_init` and `lift3`, at exactly `compile_x86`'s premises:
- `S3.compile_x86_tied`: every clause's word state is REACHED by the word run (`∃ k, WN … k W₀ W'`, with k + 3 ≤ mm machine steps),
  and clause (1)'s final word memory is related to the final store (`Layout σ' lay ∧ MemRel lay σ' m'`). RES (the resource exit)
  stays, with `ResWhy`.
- `S3.compile_x86_noovf`: the same, under `SrcInRange` (C4 (b)'s condition on the source run), with NO overflow disjunct.
- Both keep `compile_x86`'s premise `p = lower3 …`, so they tie single calls.
- **E-C3**, the driver setting (a program that CONTAINS lower3's code), is in s3/S3/Tied3S.lean. The two theorems are restated with
  `hsub` for `p = lower3 …`, by a counted replacement over the same text, through `lift3S`:
  - `S3.compile_x86_tiedS` and `S3.compile_x86_noovfS`;
  - `S3.drv_iter_tiedS`, the driver iteration TIED: `S3.drv_iterS` under `SrcInRange`, with its OVF exit refuted (`compile_noovf`)
    and its exit at X a RES that carries the word run's `ResWhy`.
  Before E-C3, the tie in that setting was `compile_x86S`'s, clauses (1)–(2) only. `compile_x86S` stays: its RES side carries
  the memory agreement (`Common`) that the tied forms trade for `ResWhy`, so neither form's RES implies the other's (a
  non-author read, clause by clause).

**Witnesses and red control.**
- `D.w5t_main` (s3/probes/TiedWit.lean) witnesses `compile_x86_tied`, and `D.w5n_main` (s3/probes/NoovfWit.lean) witnesses
  `compile_x86_noovf`. Each is a closed configuration with every premise discharged, and each lands on the MAIN side: a DONE reached
  by the word run, R3-related at the machine, its words related to the result, its memory related at the final store. Logs
  s3/logs/row660-tiedwit-001.log and row660-noovfwit-001.log: EXIT=0.
- Red control s3/mutants/TiedRed.lean (clause 2 at k + 4): EXIT=1 with exactly the 2 predicted errors (s3/logs/row660-tiedred-001.log).
- E-C3 (s3/probes/DrvWitT.lean) works at `P1`, a program that contains lower3's code AND the driver loop, where the equality forms
  have no instance. `D.w5tS` witnesses `compile_x86_tiedS`. `D.w5nS_main` lands on `compile_x86_noovfS`'s MAIN side, with RES refuted
  by `resWhy_false` and without running the machine. Log s3/logs/row663-drvwitT-001.log: EXIT=0.
- E-C3's red control is s3/mutants/Tied3SRed.lean: clause 2 at k + 4, and drv_iter_tiedS's tie at stOvf. EXIT=1 with exactly the
  3 predicted errors (s3/logs/row663-tied3sred-001.log).

**Sentences this corrects.** `compile_noovf`-style lemmas remove the OVF exit "per program" (compiler/DECLARATIONS-S3.md:251) for
the restatement, not for `compile_x86` as stated. The census below lists every public copy.

## E-C2 — the driver theorems are vacuous as stated
**The defect.** These ten theorems are VACUOUS as stated:
- `S3.drv_iter`, `S3.driver_x86`, `S3.drv_iter_R`, `S3.driver_x86_R`, `S3.drv_iter_N`;
- `K7.drv_iter_D`, `K7.router_driver`, `K7.router_served_x86`, `K7.deflate_x86`, `K7.deflate_x86_N`.

Each assumes BOTH `P = lower3 …` AND `CodeAt C P H (loopCode …)`, and no program satisfies both: lower3's output contains no
driver loop (it emits a `call` only at the `letE` frame and the entry stub, each followed by `pop r12`).

**The repro.** `CRef.loop_not_in_lower3` (s3/probes/LoopNotInLower3.lean) proves `False` from the pair, for every program. The file
is the refuter's, byte for byte. Log s3/logs/row657-loopvac-001.log: EXIT=0, 0 errors.

**What it voids.** "The router served k times", "DEFLATE at the machine" and "generic driver steps" (SUMMARY-compiler.md:33–35; the
census below) are NOT established at the machine by these theorems.

**The restatement.** Equality is replaced by containment: `hsub : ∀ a i, (lower3 …).at? a = some i → P.at? a = some i`, as
`S3.compile_x86S` already does. The proofs are the originals, ported by a counted replacement; nothing proved is edited.
- S3 (s3/S3/DriverS.lean): `S3.drv_iterS`, `S3.driver_x86S`, `S3.drv_iter_RS`, `S3.driver_x86_RS`, `S3.drv_iter_NS`.
- K7 (k7/K7/DriverKS.lean): `K7.drv_iter_DS`, `K7.router_driverS`, `K7.router_served_x86S`, `K7.deflate_x86S`, `K7.deflate_x86_NS`.
  k7 pins s3 to 859bce8, so the three S forms these call are copied into namespace K7 from the s3 text at that sha.
- Builds: k7/logs/ks-001.log (EXIT=0, 8 theorems on the standard axioms); s3/logs/row660-drvwit-001.log (DriverS as a module).

**Witnesses (non-vacuity) and red controls.**
- S3, all five: one closed program `P1` that CONTAINS lower3's code AND the driver loop at H (disjoint addresses), and a machine state
  at the loop head. `D.wdrv` (drv_iterS), `D.wdrvR` (drv_iter_RS), `D.wdrvN` (drv_iter_NS), `D.wdrvXR` (driver_x86_RS) and `D.wdrvX`
  (driver_x86S) apply each theorem with EVERY premise discharged (s3/probes/DrvWit.lean, DrvWit2.lean, DrvWit3.lean; logs
  row660-drvwit-001, -drvwit2-001, -drvwit3-001: EXIT=0). These show the premises have an inhabitant.
  - Which disjunct the machine reaches is shown through the TIED iteration (E-C3). `D.wdrv_main` (s3/probes/DrvWitT.lean, log
    row663-drvwitT-001: EXIT=0) is the MAIN disjunct at `P1`: the machine reaches the loop head again with the returned words,
    related at the source run's final store. The exit disjunct is refuted by `resWhy_false`.
  - The UNTIED drv_iterS's exit disjunct is stated at an existential step count, and it is still not refuted at the witness.
    Refuting it needs a machine-level fact. The loop reads two layout words that it never writes, so a periodicity argument would
    need a memory congruence for x86lean's step, which does not exist.
- K7, all five (k7/probes/KSWit.lean): one closed program per term that CONTAINS lower3's checked code at 0x400000 AND the driver
  loop at H = 0x4FFFFB, disjoint by address bounds (`prog_facts`), and a machine state at the loop head on the loader's image.
  - The router F's three start from the zero world, an `RInv` world (87 cells, every cell 0), where, by a reading of postF
    (l3/VIRL3/RouterTriple.lean:37; its last branch, :42, writes 1 to cell p + 1 when cell p + 0 is below 24) that no
    statement here checks and no witness uses, every call takes that short-input branch (cell 0 stays 0, so each call writes
    1 to cell 1): `wDS` (drv_iter_DS), `wRD`
    (router_driverS, its iteration included, for every k) and `wRS` (router_served_x86S, for every k). Their conclusions have no
    exit disjunct, so each lands on the loop head.
  - DEFLATE's two start from the loader's image of `initStore #[] 0 false 0` (3,626 cells): `wX` (deflate_x86S, at k = 0) and `wXN`
    (deflate_x86_NS). As for the S3 forms, these show non-vacuity, not which disjunct the machine reaches.
  - k7/logs/kswit-003.log: EXIT=0, 0 errors. The two probes that sized the placement: k7/logs/kswit-probe-001.log, -002.log.
- Red controls: s3/mutants/DriverSRed.lean (drv_iterS's containment reversed): EXIT=1, the 3 predicted errors
  (s3/logs/row660-driversred-001.log). k7/attempts/DriverKSRed.lean (drv_iter_DS's containment reversed): EXIT=1, the 2 predicted
  errors (k7/logs/ks-red-001.log). k7/attempts/KSWitRed.lean (KSWit with the loop placed inside stepT's code): EXIT=1, the 1
  predicted error, and only `bytesT` and the two DEFLATE witnesses depend on `sorryAx` (k7/logs/kswit-red-001.log).

**Note to the K7 rows above, 2026-12-08 (STATUS row 954; a non-author read, paper O88 row 522; the rows are unchanged).** Five k7
files cite a commit that has no public copy: `k7/probes/RouterWit.lean:5`, `k7/probes/RouterWitP.lean:5` and
`k7/attempts/RouterWitRed.lean:5` ("router-concrete 396af91's RouterConcrete.lean R1-R3, verbatim"), and `k7/probes/KSWit.lean:7`
and `k7/attempts/KSWitRed.lean:7` ("k7/K7/RouterConcrete.lean at 396af91"). 396af91 (2026-12-01) is on vir's local branch
`router-concrete`: no origin ref holds it or `k7/K7/RouterConcrete.lean`, and the forge does not resolve it. The five files were
added on 2026-12-03 (6d523f6, d72df47, d8b02cf), after the history rewrite, so PREREGISTRATION-SHA-MAP.tsv does not cover it. Each
probe carries R1-R3 in its own text, so each witness stands on that text. What a public reader cannot check is the word
"verbatim". vir checked it on its own clone at this note: RouterWit.lean, RouterWitP.lean and RouterWitRed.lean each carry lines
12-300 of RouterConcrete.lean at 396af91 as one block of 289 lines (their lines 21-309). That is the file's whole body between
`namespace K7` and `end K7`; the lines not carried are its header comment, its import and its `#print axioms` lines. This is the
author's comparison, and no public object repeats it. No decision moves.

**K3.** PREDICTIONS-amend-23 K3 ("the driver theorem names no program") was read in RESULTS-12 on `S3.driver_x86`, a statement with no
inhabitant. The verdict counted the statement's constants, so it still reads correctly as a count. **Re-read on the restatement:**
s3/probes/K3DriverS.lean (s3/logs/row657-k3s-001.log, EXIT=0) prints the constants of `S3.driver_x86S`, and k5/tools/k3_check.py
reads it exactly as it read `S3.driver_x86`: FALSIFIED by the tool, 100 constants, the same 21 offenders, every one in S3.* (the
compiler's own x86 stage) or `VIRBridge.Live`, and no DEFLATE, router, K5 or K7 constant. Its positive control (a constant named for
the router) is refused. K3's reading does not move.

## E-C4 — nine statements carry E-C1's untied clause (OPEN, 2026-12-07)
**How it was found.** By vir, the author of these statements, on 2026-12-07, while answering a non-author read of
SUMMARY-compiler.md (paper's O88 read). Its NOTE 4 asked only that two rows state their disjuncts, and reading the statements
to write those disjuncts found the defect. No refuter pass has read it.

**The defect.** These nine statements state their machine clause in `compile_x86`'s untied form, `∃ W', R3 … W' (runP …) ∧ …`,
and no word run reaching W′ appears in the statement:
- S3: `compile_x86_proved` (s3/S3/Proved.lean:43), `compile_x86_provedS` (s3/S3/Contain.lean:105), `compile_entry_run`
  (s3/S3/Entry.lean:199), `compile_x86_noarith` (s3/S3/NoArith.lean:449);
- K7: `router_x86` (k7/K7/RouterX86.lean:21), `router_triple_x86_p` and `router_triple_x86` (k7/K7/RouterTriple86.lean:17, :50),
  `router_triple_x86_proved_p` (k7/K7/RouterProved.lean:16), `router_entry` (k7/K7/RouterEntry.lean:147).
In each, the DONE side relates the result words to the value and no memory cell to the final store, and an OVF disjunct, where
one exists (`compile_x86_noarith` has none), is met by any machine that returns OVF. The theorems are true, and the compiled
code is not affected.

**What it bears on: K7's second conjunct.** "Carries the L3 triple to the machine" (RESULTS-12 Addenda 6 and 8) is
`router_triple_x86`. Its conclusion puts R4's post-state on the SOURCE run's final store, and its machine clause is the untied
form. So, as stated, the post-state is not carried to the machine's memory. K7 (2) is to be re-read, by the author and then a
non-author; this erratum alone does not move the verdict. A tied route exists: `S3.compile_x86_tied` (E-C1) relates clause (1)'s
final word memory to the final store, and its instance at F would carry the post-state to the machine.

**How the population was read.** Every theorem statement in s3/ and k7/ at ad6ce9f0 (570), each cut at its end by the
campaign's statement-end rule (the first non-`let` `:=`, or the first match arm). Ten bind `∃ W'` and relate it by `R3` with no
`WN … W'`: `compile_x86` (E-C1) and the nine above, each read clause by clause. Controls that read OUT: `compile_x86_tied` (tied
by its word run), `gen_ovf` and `F_need` (no such clause). A first census, earlier the same day, cut each statement at its
first line-final `:=`. It read 465 statements, ran past `gen_ovf` (match arms) and `F_need` (`:= by decide`) into the next
theorems, and named those two in place of `compile_x86_noarith` and `router_x86`.

**Owed, in this order.** (1) K7 (2)'s re-read. (2) A tied restatement beside each member, by E-C1's route (for the router, an
instance of `compile_x86_tied` at F). (3) The census of the public copies, each copy annotated in the same act.

## The census of the public copies (2026-12-03, vir master 1cc677e)
**Population.** Every line of the tree's prose (`*.md`) that names a corrected theorem or one of its public phrases, by `git grep -n
-i -F` (case-insensitive), one needle at a time:
- E-C2: the ten names above, each by its BARE name (`drv_iter`, not `S3.drv_iter`: the bare needle also hits the qualified form),
  and the phrases "served k times", "DEFLATE at the machine", "generic driver" and "compose a
  machine-level call";
- E-C1: `compile_x86` as a whole identifier (the needle also hits `compile_x86S`, `compile_x86_noarith`, `compile_x86_proved`; those
  hits were dropped by the identifier rule).

Every hit was read in its context. A line JOINS when it states, declares or scores what a corrected theorem establishes.
**JOIN, E-C2 (53 prose lines in 8 files, and one Lean header comment):**
- RESULTS-12.md: 32, 50, 76, 86, 88, 92, 93, 96, 107.
- SUMMARY-compiler.md: 33, 34, 35.
- REVIEW-O95-2026-11.md: 86, 97, 99.
- compiler/DECLARATIONS-DRIVER.md: 64, 75, 79, 80, 91, 92, 98, 104, 112, 115, 119, 132.
- compiler/DECLARATIONS-K7.md: 100, 101, 107.
- compiler/STAGE-S3.md: 35, 40, 46, 49, 50, 63, 64, 65.
- k7/STAGE-K7.md: 141, 155, 157, 159, 163, 164, 170, 171, 178, 179, 180, 181, 182, 183. (163 is the heading "the router SERVED k
  times at the machine", which a case-sensitive needle misses; found by the byte-check.)
- object-NOCHECK/OBJECT-NOCHECK-ENTRY.md: 11 ("already compose a machine-level call"). This is a frozen object: it is annotated
  here, not edited.
- k7/K7/RouterDriver.lean:2–5, the header comment of the file that declares `router_driver` and `router_served_x86` ("the router
  SERVED k times at the x86 machine", naming `drv_iter_D`). Lean comments are outside the population; the byte-check found it. It
  is a proved file, so it is annotated here, not edited.

**JOIN, E-C1 (4 sentences in 4 files):**
- RESULTS-12.md:47–49 ("a finishing run ends at the machine returned DONE … or at OVF").
- compiler/STAGE-S3.md:16–20 (the same reading of the three clauses).
- compiler/DECLARATIONS-S3.md:251 ("`compile_noovf`-style lemmas remove it per program").
- k7/STAGE-K7.md:57–61 (`router_x86`, `compile_x86` at F: "finish → returned stDone with the words related to the value, or OVF").

**Read, not joining (the reason).**
- E-C2 needle hits about RES for DEFLATE as a stated limit, not about a result: DECLARATIONS-DRIVER.md:121, REVIEW-O95-2026-11.md:103
  and 127, SUMMARY-compiler.md:48.
- Going-red records (true of their mutant builds): DECLARATIONS-K7.md:111, STAGE-K7.md:161.
- OBJECT-NOCHECK-ENTRY.md:40: a size estimate by analogy with Driver3's file.
- E-C1 needle hits that describe `compile_x86`'s FORM accurately, or use it as a premise list, a pinned statement, or a count:
  RESULTS-12.md:31 and 107, SUMMARY-compiler.md:9 and 17, REVIEW-O95-2026-11.md:92 and 151, compiler/STAGE-S3.md:22, 38, 52, 59, 459
  and 462, compiler/DECLARATIONS-S3.md:245–250, 254, 773, 775 and 776, compiler/DECLARATIONS-K7.md:27 and 48,
  compiler/DECLARATIONS-DRIVER.md:69 (the driver's proof route), errata/ERRATA-NOCHECK.md:10, RESULTS-15.md (7 lines), RESULTS-16.md
  (4 lines), s3/DECLARATIONS-NOCHECK.md:8, s3/DECLARATIONS-NOCHECK-ENTRY.md:9–10.
- Frozen objects and predictions (asks, not claims): object-NOCHECK/OBJECT-NOCHECK.md (8 lines), OBJECT-NOCHECK-ENTRY.md (4 lines),
  predictions/PREDICTIONS-amend-26.md (4) and -amend-27.md (2).

**Outside vir.** salt (main ce174bda2bb0), x86lean (master 5af7cc4d5ef8), saltbench (main 31199cdccdd6) and fleet-guide (main
0e0ae0338db9) hold 0 lines, in every file, for each of the fifteen needles (the ten names, the four phrases and `compile_x86`). The
same needles hit in vir, so the instrument can fire.

**LIMITS.** The census reads the tree at 1cc677e, not built PDFs or other forge surfaces. A sentence that makes one of these claims
in words sharing none of the needles would be missed. Lean comments and docstrings are not in its population. The byte-check
measured that hole for E-C2: its four phrases over `*.lean` hit one line, k7/K7/RouterDriver.lean:2, listed above.

**ROUTES (2026-12-07).** This erratum is an overlay: the census above is the annotation of every copy it lists, and no copy is
edited. An overlay reaches a reader only through a route, and until 2026-12-07 no reader document named this file. A non-author
read (paper, O88) found that gap at SUMMARY-compiler.md and REVIEW-O95-2026-11.md. Now README.md names every errata file.
SUMMARY-compiler.md's corrected rows carry the erratum id, with a line under each table and its Addendum 1. REVIEW-O95-2026-11.md's
JOIN lines carry a dated pointer to its 2026-12-07 section, one at :86 and one ending the item at :96–99. Each route is an insertion, and no sentence it points at is changed.

## Rows about the object's own text (written 2026-12-08, STATUS row 952)
These two rows concern OBJECT-COMPILER's preamble, not a statement. Neither moves a statement, a count or an order. Both were
found by a non-author read (paper, O88, row 512) and checked by vir.

| id | where | the defect | found by | decision |
|---|---|---|---|---|
| E-C5 | OBJECT-COMPILER.md line 36, the kept draft preamble's stamp "Drafted 2026-11-06 ~12:4x PST by the 29th vir head" | The stamp is later than the commit that first carries the draft in the fleet's private record (commit e55e5afbb2, 2026-11-06 12:26:49 PST), and later than vir's post announcing the draft (@98,039,305, 2026-11-06 12:27:06 PST). The 29th head banked at 2026-11-06 12:27:18 PST (@98,041,337). A file cannot be written after the commit that adds it, so **the order of record is the commit's** (the class of ERRATA-PREDICTIONS P-E1). | paper (O88, row 512), 2026-12-08; the commit's time checked by vir in the fleet's record | No fork, prediction or pin order moves: the pin's order holds by commits (a5edcc7). The object is not edited. |
| E-C6 | OBJECT-COMPILER.md line 10, "except three redactions: two bus offsets (`@[bus]`) and one pointer to the fleet's private record" | The pinned text differs from the draft in exactly two lines: line 36, where one bus offset became `@[bus]`, and line 38, where the draft's name for the fleet's record became the private-record pointer. That is TWO redactions (one bus offset and one pointer), not three. The file holds `@[bus]` twice, and one of the two is line 10's own declaration. The pin commit's message, "three redactions declared" for both drafts, counts the two files' total (DEFLATE 1, COMPILER 2). | paper (O88, row 512), 2026-12-08; `diff` of the draft against the object, by vir | Read line 10 as "except two redactions: one bus offset (`@[bus]`, line 36) and one pointer to the fleet's private record (line 38)". Nothing hidden moves. |
