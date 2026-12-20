# RESULTS-STEPS-STRLCPY-Z: strlcpy's step bound in L, the index of src's first zero (STATUS-vir row 1012)

Scored 2026-12-20 against PREDICTIONS-STEPS-STRLCPY-Z.md, pinned at 2b1458c9 (00:34:09 -0800), its ADDENDUM 1 at f1e8585e before
ZX2b and ZX3b existed. The order: the pin commit holds no checker, instance or start file; the checker's first build, bf-1258, began
at 00:50:20 (its `logged-build: start=`). Every build below is judged by its `saltbuild EXIT` line.

## The result
`strlcpy_x86_steps_z` (Brownfield/S2B/X86SvStepsZ.lean, bf-1263): on exactly the premises of `strlcpy_x86_reaches`, strlcpy,
compiled with dsize as a constant, reaches within **13,518 + 1,192 · dsize.toNat + 3,513 · L.toNat** steps of the x86 model a
state that holds the value it returns (`BitVec.ofInt 64 L`), L the index of src's first zero (`NoZ s fs L` and
`BitVec.ofInt 8 (fs (s + L)) = 0` are among the premises). Axioms: propext, Classical.choice, Quot.sound.
Against row 1009's `strlcpy_x86_steps` (10,083 + 1,192 · dsize + 3,513 · Ls) the difference is 3,435 - 3,513 (Ls - L): since
L < Ls it is never larger, 78 steps smaller when the zero is the capability's last cell, and 3,513 smaller for each further cell.

Limits: row 1009's stand (dsize is a constant of the compiled program, one program per dsize; the steps counted are T's output's,
MOVECHK's probe loads included; clang -O0 and T are trusted; one byte takes one 8-byte cell; a step is one instruction of the Lean
x86 model, not a time). The bound reads the memory (L is where the first zero is); it says nothing of the machine's memory besides
the answer. A claim of the checker gives each word of the argument one role (ADDENDUM 1).

## Scores
| id | prediction | score | evidence |
|---|---|---|---|
| ZN1 | the checker names no program, imports StepsCheck2 (and StepsCheckL), at most 1,500 lines; no existing file edited | HOLDS for every Lean file and script: StepsCheckZ.lean is 1,422 lines, imports StepsCheck2 and StepsCheckL (for `chk_ok`, `eq_off`), and holds no "strlcpy". `git diff --diff-filter=MDR 2b1458c9` lists one file, PREDICTIONS-STEPS-STRLCPY-Z.md itself, which carries the appended ADDENDUM 1 (no word of the pinned text changed). The pinned scripts are imported by the addendum's, not edited. | the diff; `grep -c strlcpy` 0 |
| ZN2 | the kernel accepts the 16 claims, dsize a variable; X86SvStepsZ < 60 s; footprint < 8 GB | HOLDS: `sv_labelsZ` green in bf-1263; the whole run 4.9 s from the wrapper's start to its end (imports built); footprint 0.61 GB, watched 1 process (footprint_guard_all.py by proc_pid_rusage, row 1011). | bf-1263; probes/steps2/bf-1263.fg.txt |
| ZN3 | strlcpy_x86_steps_z within 13,518 + 1,192 dsize + 3,513 L; premises exactly strlcpy_x86_reaches's; three axioms | HOLDS. `premises_same_z.py` reads EQUAL (1,497 characters each); its controls DIFFER: C1 another program's theorem (1,435), C2 the Z theorem's own binders less `(hLn : NoZ s fs L)` (1,478), a one-binder change (row 1009's read, F9). The statement is spliced by the generator from `strlcpy_x86_steps`'s own text. | bf-1263 axioms line; premises_same_z.py rc 0 |
| ZN4 | the nine controls, each the script's list | HOLDS for seven: ZX0 [3, 12], ZX1 [3, 12], ZX4 [7], ZX5 [4], ZX6 [12], ZX7 [3, 12], ZX8 [3, 12]. **FALSE for ZX2 and ZX3**: predicted [3, 12] and [3, 10], the checker refuses [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13] for both (bf-1265 printed them). The checker's entry gives each word one role; both controls put two roles on one word and lose the later, so every mode-(i) call fails; the script compared names. ADDENDUM 1 (pinned before they ran): ZX2b [0, 3, 12] HOLDS; ZX3b accepted and ZX3b' refused HOLD. | bf-1264 (red at sv_zx2, sv_zx3 only); bf-1265; bf-1266 |
| ZN5 | word-level runs | DERIVED AT THE PIN, NOT A TEST: 3,312 runs with a zero in src, none over, 1,936 exactly at the bound. | strlcpy_z_claims.out |
| ZN6 | at most 12 runs from the checker's first build to its first green; at most 25 from the pin to the first green theorem | HOLDS: 2 (bf-1258 the definitions, bf-1259 every proof, green); 8 from the pin (bf-1290, 1291, 1258, 1259, 1260, 1261, 1262, 1263). | the logs |

## The controls, by arm
| id | the change | arm it reaches | found |
|---|---|---|---|
| ZX0 | rz 0 at every label | the rate (CHECK) | [3, 12] |
| ZX1 | without Z-TEST | Z-TEST | [3, 12] |
| ZX2b | the src base word 9 -> 4 | Z-LOAD's base check at 3 and 12; label 0's call passes a constant to word 4 | [0, 3, 12] |
| ZX3b / ZX3b' | one store, its cap words playing [dbase, dlen] / [base, len] | Z-STORE | true / false |
| ZX4 | label 7 never assumes ZP | Z-CALL's region condition | [7] |
| ZX5 | label 4's box every x | Z-CALL (ii), "never" | [4] |
| ZX6 | the a of 12 and 13 one less | CHECK at the test | [12] |
| ZX7 | rz 3,512 at 0-14 | the rate | [3, 12] |
| ZX8 | without Z-KNOWN | Z-KNOWN | [3, 12] |
| ZX2, ZX3 | two roles on one word | the entry's one role per word, at every mode-(i) call | [0-3, 5-13] (not as pinned) |
Arms no control isolates: X-MOP, X-TEST, X-CALL, D-IDX, D-ZERO (StepsCheckL's, whose controls LX0-LX6 reached X-TEST and the rates).

## What was built
- `Brownfield/StepsCheckZ.lean` (1,422 lines; written by an executor from the seat's brief, a fleet record outside this
  repository, and read by the seat against the design: the built source hash 6cfef6663c3c9f48 equals the file's).
- `Brownfield/S2B/SvZeroStart.lean`: the start's zero cell in the word memory (`sv_zero_word`), no dst cell at its address
  (`sv_zero_disj`), a word's low byte as the tests read it (`ofInt8_ofInt64`).
- `Brownfield/S2B/X86SvStepsZ.lean`, `X86SvStepsZCtl.lean` by `probes/steps2/mk_sv_steps_z.py` from strlcpy_z_claims.out;
  `X86SvStepsZCtl1.lean` by `mk_sv_steps_z_add1.py` from strlcpy_z_claims_add1.out; `probes/steps2/ZXProbe.lean` (bf-1265).

## Slips
- bf-1290: `norm_num` in a file with no Mathlib tactic import.
- bf-1261: the generator guessed a field name (`LP.zc`; the checker's is `LP.zi`), and bf-1262 the second place it was used, then
  two `omega` goals over unreduced structure projections and `BitVec.toInt 0`.
- ZX2 and ZX3: the script's model of the call and store checks compared word names; the checker compares roles.

## The non-author read
Not yet.
