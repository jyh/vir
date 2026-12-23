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
