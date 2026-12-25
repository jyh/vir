# PREDICTIONS-CARES-CALLER: the caller's moves between the two passes of c-ares 1.11.0 as 17 instructions, run (row 1147, step 1 of PRICE-CARES-CALLER-CODE.md)

Pinned 2026-12-22 by the 357th vir head, BEFORE any build of the two files named below. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

## The object

- `tools/mk_caller_code.py OUTDIR` writes both files; two runs wrote the same bytes.
- `Brownfield/S2B/CallerCode.lean`, 226 lines, SHA-256 first 16 hex digits 2df59624d8e93767.
- `attempts/CallerCodeReds.lean`, 431 lines, f409dae61ec183ca: two copies of the module's namespace, one mutant each. Not imported by the library.
- `tools/open_census.py` on the module before the pin: 0 findings (10 named opens; `X86` and `S3` opened whole).

## What the module claims, on its premises

`caller_called`: IF a program p has at `rip` the sixteen straight-line instructions `callerL l.length` and behind them a call of 0x200000000000 (`CodeAt`), the machine is not stopped, the answer cell (0x200120000000) holds Lu, and the name's cells hold l, at most 2^20 of them, THEN after 17 steps of p the machine is the writer's machine at its call, `Called l Lu R`, with R the address behind the call, and its memory is the first machine's with seven words written. `caller_called_closed`: one closed call, on a program that holds the caller alone, from `cpu2` with `rip` at the caller and a 2 in the answer cell: the fourth argument cell holds a pattern before and 2 after.

What it does NOT claim is in the module's header: no program with the count or a writer in it; not that the count's run ends at the caller; one caller per length of name; nothing of `rax`; not the library's caller; no bytes; no processor.

## The predictions

- **CC1.** The module builds with `saltbuild EXIT=0` and no error **at its first build**. What would falsify it most likely: the closing `rfl` of `caller_mem` (it must see that the wrapper's 8-byte write is `writeN … 8` and fold three sums of addresses), or the `show` in `split` (17 as the list's length and one).
- **CC2.** Four own `#print axioms` lines (`caller_regs`, `caller_mem`, `caller_called`, `caller_called_closed`), each naming no axiom outside `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`.
- **CC3.** No warning is predicted or excluded.
- **CC4 (R1).** In the reds file, namespace `S2BCallR1` (the caller sets rsp to 0x200110100008): exactly ONE error, at line 39, the closing line of `caller_regs`. Nothing else in that namespace fails: `caller_mem` does not read rsp, and every later proof uses `caller_regs` by its statement.
- **CC5 (R2).** In namespace `S2BCallR2` (the closed call claims a 3 in the fourth argument cell): exactly ONE error, at line 428, the `exact` of `caller_called_closed`, a type mismatch.
- **CC6.** So the reds file ends with `saltbuild EXIT` not 0 and two errors in all. Columns are not pinned: the first is expected at the `rfl` of that line (column 122) or at the start of the tactic on the line above it; the second at `h.arg3` or at the bracket.

## What a red or a green would NOT show

A green module shows nothing about an image: the closed program holds the caller alone. R1 shows that the proof needs the stack pointer's constant; it does not show that every constant is needed (one mutant, one constant). Read by nobody but its author at the pin.

## Addendum 1 (2026-12-22, the same head): CC1 IS FALSIFIED; the module is mended and pinned again BEFORE its second build

**bf-1541, the first build of the module as pinned above (2df59624d8e93767): `saltbuild EXIT=1`, two errors.** 141:8, `(kernel) deep recursion detected`, at `caller_called` (Lean's elaborator accepted the proof and its kernel did not); 217:131, a timeout at `whnf` after 200,000 heartbeats, at the argument `pC_code` of the closed call. `caller_regs` and `caller_mem` printed their axiom lines (`propext`, `Quot.sound`). The reds were not run. CC1 was wrong; neither of the two places that it named as likely was the place.

**The mend** (the generator, and the two files written again; no statement of `caller_regs`, `caller_mem` or `caller_called` is changed):
- in `caller_called`: the call's target is canonical by `canonical_of_lt` in place of an evaluation by the kernel; the stack pointer's subtraction is rewritten by `e8` before the closing `rfl` of the memory, with the old `rfl` as the second branch. **Which of the two the kernel refused is NOT known**: the error names the declaration only.
- in the closed call: the program is placed at `cpuC.rip` and holds the list `LcC`, written with the name's length as the theorem writes it, and the return address has a name, `retC`, so that the three arguments meet the theorem's statement by unfolding one name each. `caller_called_closed` now states `Called … 2 retC …`.

**The second pin.** `Brownfield/S2B/CallerCode.lean`, 235 lines, 51365fbab5717bb3; `attempts/CallerCodeReds.lean`, 449 lines, e0edef134cf16875; two runs of the generator wrote the same bytes; `tools/open_census.py` on the placed module: 0 findings.

- **CC1b.** The mended module builds with `saltbuild EXIT=0`. Not "at its first build": it is the second.
- **CC2** stands as written (four own axiom lines, no `sorryAx`).
- **CC4b (R1).** ONE error in namespace `S2BCallR1`, at line 39 of the reds file.
- **CC5b (R2).** ONE error in namespace `S2BCallR2`, at line 446, a type mismatch.
- **CC6b.** Two errors in all in the reds file.

The committed log bf-1541 has ONE line changed by hand (4731, lake's trace of its search path on a failed build): the tree's own prefix on this machine is replaced by `<tree>`.

## Addendum 2 (2026-12-22, the same head): CC1b IS FALSIFIED TOO; ROW 1147 IS OPEN, AND THE MODULE IN THE TREE IS NOT A RESULT

**bf-1542, the build of the mended module (51365fbab5717bb3): `saltbuild EXIT=1`, ONE error:** 141:8, `(kernel) deep recursion detected`, at `caller_called`, as in bf-1541. The timeout of the closed call is gone. The reds were not run (bf-1543 does not exist).

- **`caller_called` is NOT a theorem.** Lean's elaborator accepts its proof and its kernel refuses it. The axiom line of bf-1542 for it names `caller_called` ITSELF: a refused declaration stays in the environment as an axiom, and `caller_called_closed` rests on that axiom. Neither is checked. `caller_regs` and `caller_mem` are checked (`propext`, `Quot.sound`), and so are the eight read-back lemmas (no error at them; they print no axiom line of their own).
- **The step that the kernel refuses is not known.** It is not the evaluation of `canonical` (replaced in the mend; the error stayed). The error names the declaration and no place in it.
- **Next, not done by this head:** the proof of `caller_called` cut into lemmas of their own (the 17 steps as one step from the sixteen's machine; the machine after the call as a record; its memory; its registers), so that the kernel names the one it refuses; then a third pin.
- CC2 is false as it stands for bf-1542 (an axiom outside the three). CC4, CC5 and CC6 are not tested.
- **Correction of Addendum 1's last line:** the committed log bf-1541 has TWO prefixes replaced by hand, the tree's (`<tree>`) and the toolchain's (`<elan>`); bf-1542 the same two.

Until a build is green, `Brownfield/S2B/CallerCode.lean` is a file that does not build: the branch is not pushed with it in this state.

## Addendum 3 (2026-12-22, the 358th vir head): the third pin, BEFORE any build of the three files named below

**What the two mends did not read.** This tree already holds the same failure and its cure. In `epi_run` (Brownfield/WrapEpi.lean, rows 1000 and 1001; bf-1175 to bf-1184) a field of a step's record was read at a concrete run, `{ execL C epiL s with … }.stopped` against `(execL C epiL s).stopped`: Lean's elaborator timed out, and when that was cured the kernel timed out at the same declaration. The cure was four lemmas that read the record's fields over ANY machine (`ret_stopped` and its three neighbours), used by their statements. PREDICTIONS-TAILCALL.md measured the same step in `tail_call` at about 198,400 of 200,000 heartbeats. The proof of `caller_called` that bf-1541 and bf-1542 refused has that shape at five places (the old `hst`, `hrip`, `hmem`, `hreg`, `hrsp`), over sixteen instructions where `tail_call` has three. **This is a reading of the tree's record, not a measurement**: neither build named a step.

**So this pin does two things.**
- **The module is written again in the cured form.** A new section 2 reads a call's step over any machine e (`afterCall_stopped`, `afterCall_rip`, `afterCall_mem`, `afterCall_rsp`, `afterCall_get`, and `callA_fields`, which gives the five facts of `stepP p e` behind a call). A new section 3 holds the old proof's steps as lemmas of their own (`caller_len`, `caller_run`, `caller_split`, `caller_step`, `caller_sp`, `caller_push`, `caller_at`), so that a refusal by the kernel names its lemma. `caller_called` is two lines over them. **Its statement is byte-equal to bf-1542's** (six lines, compared by `cmp`); `caller_regs`, `caller_mem`, the eight read-back lemmas and the closed call (now section 4) are not changed.
- **A probe asks the kernel which old step it refuses.** `attempts/CallerCodeProbe.lean` imports the module and states six theorems with the OLD tactic text, each at the sixteen's machine: `P_split` (the old `split`), `P_st`, `P_rip`, `P_mem`, `P_reg`, `P_rsp` (the old `hst`, `hrip`, `hmem`, `hreg`, `hrsp`, behind `rw [e4]` where the old proof had `rw [split, e4]`). The old proof's last step, the `refine` and its eight bullets, is the module's `caller_at` nearly word for word and is not copied.

**The object of the third pin.** `tools/mk_caller_code.py OUTDIR` writes three files; two runs wrote the same bytes.
- `Brownfield/S2B/CallerCode.lean`, 309 lines, 1ae526153ffef1df.
- `attempts/CallerCodeReds.lean`, 597 lines, 232359fefbeef62a.
- `attempts/CallerCodeProbe.lean`, 79 lines, 6ac32e0e82121fbc. Not imported by the library.
- `tools/open_census.py` on the placed module and probe: 0 findings over 2 files. The new names were also searched in the x86lean package's sources, which that census does not index: 0.

**The predictions.**
- **CC1c.** The module builds with `saltbuild EXIT=0` and no error. It is its third build. What would falsify it most likely: an error of the elaborator in a new lemma, at the `exact` of `callA_fields` (five terms against a record), at the `rw` of `caller_push` (four rewrites in a fixed order) or at the `rw` of `caller_split` (it ends on `runP_1`); or the kernel again, and then it names a lemma.
- **CC2c.** Four own `#print axioms` lines, as CC2: no axiom outside `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`; `caller_called` does not name itself.
- **CC4c (R1).** ONE error in namespace `S2BCallR1`, at line 39 of the reds file. The mutant changes the list and not the statement of `caller_regs`, so every later lemma, the new ones included, uses the unchanged statement.
- **CC5c (R2).** ONE error in namespace `S2BCallR2`, at line 594, a type mismatch.
- **CC6c.** Two errors in all in the reds file.
- **CP1 (the probe).** The probe file ends with `saltbuild EXIT` not 0 and exactly ONE error: `(kernel) deep recursion detected` at line 24, column 8, the name `P_st`. `P_split` (16), `P_rip` (33), `P_mem` (42), `P_reg` (56) and `P_rsp` (67) are checked. My reason: `P_st` hands the kernel `st3`, a fact on `(execL …).stopped`, where the goal is `.stopped` of the record; `stopped` is a definition and not a field, so the kernel compares the record with the run itself before it unfolds either side, and to see that they differ it evaluates the sixteen instructions and their writes. The other four read a true field, which the kernel projects first.
  What would falsify CP1: a second probe refused, or another in place of `P_st` (I rate `P_mem` next); a refusal of another kind at line 24 (a timeout of the kernel: the site right, the kind wrong); an error of the elaborator in a probe (the old text stands at a new goal); NO error at all. In that last case the refusal lay in how the old proof's steps stood together in one declaration, and this page does not know it.

**What these builds would NOT show.** A green module shows that the cured form is checked, not why the old one was refused: only the probe speaks to that, and it speaks of each step standing alone. The author's record on this row is two predictions falsified out of two; nobody but the author has read the three files at this pin.

Logs: bf-1543 (the module), bf-1544 (the reds), bf-1545 (the probe). The reds and the probe are fired only if the module is green.
