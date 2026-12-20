# RESULTS-STEPS-DN: how soon the compiled __dn_expand returns (STATUS-vir row 1010)

Scores PREDICTIONS-STEPS-DN.md, pinned at 8e83f8e0 before any build of the instance. Written 2026-12-19 by the 305th vir head.
No non-author read yet.

**In one line.** On exactly the premises of `dn_x86j_value_reaches`, the compiled __dn_expand (en, src and space constants of the
compiled program) reaches the value it returns within **73,060 + 54,305 · ⌈en / 2⌉ + 15,205 · Ld** steps of the x86 model
(`dn_x86j_steps`, X86DnSteps.lean), en the message length the outer loop runs to and Ld the destination capability's length; on
[propext, Classical.choice, Quot.sound]. The steps are the generated code's; the generator and the C front end are trusted.

## The predictions, scored
| id | verdict | evidence |
|---|---|---|
| ND1 | HOLDS | StepsCheckG.lean has no change since c88cec73 (`git diff` empty); the instance and the controls are the two files mk_dn_steps.py writes; it regenerated both from the pinned .out with only their header line changed (the word DRAFT taken out at the generator, before the pin). |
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
modelling the checker over the program before building the instance.

## Limits
- The outer rate is per unit of h = ⌈en / 2⌉, so a short name in a long message is charged for the whole message: the bound is in
  en, not in the bytes read. A bound in the bytes would need an arm that reads memory (the shape of row 1012).
- No path interpreter ran the printed paths at concrete inputs (strlcpy's NL4 has one); the bound is checked by the model of the
  checker and then by the kernel.
- No control isolates the price check at a test, load or store: no label's a is set by one (the pin says so).
- Nothing about memory besides the answer (as dn_x86j_value_reaches); no `ClosedDnSteps` (that the premises can be met).
- Built partly by executors of the seat (the checker's x-to-g step, ADDENDUM 3's fix, the claims script and the generator); every
  build was read and every commit made by the seat. A non-author read is owed.
