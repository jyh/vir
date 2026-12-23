# RESULTS-STEPS-DN: how soon the compiled __dn_expand returns (STATUS-vir row 1010)

Scores PREDICTIONS-STEPS-DN.md, pinned at 8e83f8e0 before any build of the instance. Written 2026-12-19 by the 305th vir head.
Read by a non-author (reader-1010, a fresh subagent, no Lean run): HOLDS WITH CORRECTIONS, F1 to F7, all taken below (a seat
brief).

**In one line.** On exactly the premises of `dn_x86j_value_reaches`, the compiled __dn_expand **of musl v1.1.2**
(object-MUSL/dn_expand_fixed.c, TypedDn.lean:2-3; en, src and space constants of the compiled program) reaches the value it returns
within **73,060 + 54,305 · ⌈en / 2⌉ + 15,205 · Ld** steps of the x86 model (`dn_x86j_steps`, X86DnSteps.lean), en the message length
the loop counter runs to and Ld the destination capability's length; on [propext, Classical.choice, Quot.sound]. The steps are those
of the code T (tools/llvm2s1.py) and the compiler generate from clang -O0's output; T and clang are trusted. *(The read's F1: v1.1.1,
object-MUSL/dn_expand.c, loops with `for (;;)` and can run forever: no such bound holds for it.)*

## The predictions, scored
| id | verdict | evidence |
|---|---|---|
| ND1 | HOLDS | StepsCheckG.lean has no change since c88cec73 (`git diff` empty); the instance and the controls are the two files mk_dn_steps.py writes; it regenerated both from the pinned .out with only their header line changed (the word DRAFT taken out at the generator, before the pin). After the pin, the read regenerated both in a scratch copy: `cmp` rc 0, and their hashes equal the build logs' file hashes (F3). |
| ND2 | HOLDS | bf-1255: saltbuild EXIT=0, 0 errors, no warning in the file: `dn_labels` (the 32 claims as written, en src space variables, by_kernel), `dn_lenG`, `dn_bodyG`. The whole build took 16.5 s by the log's start and end stamps (an upper bound for the module); footprint 1.42 GB (footprint_guard_all, row 1011's reader). |
| ND3 | HOLDS | `dn_start` green (bf-1255), on [propext]. |
| ND4 | HOLDS | `dn_cheap` green: 73,057 + 54,305 · h + 15,205 · d at the word level. |
| ND5 | HOLDS | `dn_x86j_steps` green, the bound as predicted, its premises the reaches theorem's (mk_dn_steps.py: EQUAL, 1,540 characters; control strlcpy_x86_reaches DIFFERS); axioms: dn_cheap and dn_x86j_steps [propext, Classical.choice, Quot.sound], dn_labels and dn_start [propext]. |
| ND6 | HOLDS | 1 run of Lean to the first green (bf-1255), against at most 6. |

## The controls (bf-1256, X86DnStepsCtl.lean, by_kernel: a different list would be a red)
| id | the change | refused, as pinned |
|---|---|---|
| M1 | ParG.dload false | [22, 23] |
| M2 | rd 15,205 to 15,204 at the 23 labels with rd > 0 | [22, 23] |
| M4 | k = 1 (ADDENDUM 2's measure) | [29] |
| M5 | rx 54,305 to 54,304 at the 23 labels with rx > 0 | [29] |
bf-1256: saltbuild EXIT=0, 0 errors. M3 (arithG without its gl arms) is the model's only, as the pin says: GKProbe2 (bf-1250, bf-1251) is its
Lean counterpart on a small loop.

## The route, in builds
Arms A and B, 3 builds (bf-1239 to bf-1241); C's word facts 2 (bf-1242, bf-1243); C step 1, 2 (bf-1244, bf-1245); step 2, 4 with its
probe and red (bf-1246 to bf-1249); arithG's gl rule, 2 (bf-1250, bf-1251); ADDENDUM 3's fix, 3 (bf-1252 to bf-1254); the instance
and its controls, 2 (bf-1255, bf-1256). 18 builds against the price's 10 to 19; the design was wrong once (ADDENDUM 3), found by
modelling the checker over the program before building the instance. *(The read's F4: the total hides the arms. A and B took 3 builds
against 3 to 6; C took 13, bf-1242 to bf-1254, against its 4 to 8: the design error and two probes' reds; the instance 2 against 3 to
5. Commit 18dcafd6's "3 builds of C's 4 to 8" miscounts: the step-2 rewrite alone was bf-1246 and bf-1247. bf-1256's log records
the module's own build at 7.2 s.)*

## Limits
- The outer rate is per unit of h = ⌈en / 2⌉, so a short name in a long message is charged for the whole message: the bound is in
  en, not in the bytes read. A bound in the bytes would need an arm that reads memory (the shape of row 1012).
- No path interpreter ran the printed paths at concrete inputs (strlcpy's NL4 has one); the bound is checked by the model of the
  checker and then by the kernel.
- No control isolates the price check at a test, load or store: no label's a is set by one (the pin says so). *(The read's F5: three
  more arms are reached by no dn_expand control, only by the small probes: the zi-callee rule (GKProbe GF-GH, GKProbe3 K6-K8), the
  FAULT leaf (KProbe K2, K3) and startG's constant bound (GKProbe3 P4, P5). And M1 turns off D-LOAD and D-STORE together, labels 22
  and 23 also loading dest before they store: that D-STORE is needed is shown by reading, the read's least-a recomputation agreeing
  (labels 22 and 23: 21,651 without the store, the table's 6,446 with it).)*
- *(The read's F2, the standing limits row 1009's page carries:)* one byte takes one 8-byte cell; the probe loads the compiler adds
  before an access are counted, in the copy-loop rate too (bf-1238.log:2831); a step is one instruction of the x86 model, not a time;
  the d term is in Ld, the capability's length, not min(space, 254).
- Nothing about memory besides the answer (as dn_x86j_value_reaches). No `ClosedDnSteps`; but the premises are known to be met:
  ClosedDn.lean:17's closed call of the reaches theorem meets the same text (bf-1122, EXIT=0; those files unchanged since), and at
  its arguments this bound is 429,300 steps (the read's F6).
- *(The read's F7, notes:)* mk_dn_steps.py's premise check is EQUAL by construction (it copies the binders), and its control is another
  program's theorem; its docstring says nothing is typed, yet it types the 3 of `s3_refines_n`, 65,535 and 2^63; GKProbe2 no longer
  compiles (ParG gained a field), but `arithG` is unchanged since, so its evidence stands; bf-1252's version of GKProbe3 is not in
  git (bf-1253's is).
- Built partly by executors of the seat (the checker's x-to-g step, ADDENDUM 3's fix, the claims script and the generator); every
  build was read and every commit made by the seat. The read (above) is by a fresh subagent, not by another seat.

## Erratum (2026-12-20, STATUS-vir row 1019)
- X86DnSteps.lean's generated header said the compiled __dn_expand "reaches its answer" within the bound: more than `dn_x86j_steps`
  says. It bounds the steps until the machine holds the value __dn_expand returns and says nothing of the bytes it writes into dest
  (its docstring), and `dn_x86j_value_reaches`, whose premises it takes, gives the value alone. mk_dn_steps.py's header now says
  "returns its value … says nothing of the bytes __dn_expand writes into dest"; X86DnSteps.lean regenerated from it
  (X86DnStepsCtl.lean byte-identical; the generator's premises comparison EQUAL again, its control DIFFERS) and rebuilt (bf-1278).
  This page and PREDICTIONS-STEPS-DN do not use the phrase. Row 1017's non-author read found it (its F1, in sudo's step file).
