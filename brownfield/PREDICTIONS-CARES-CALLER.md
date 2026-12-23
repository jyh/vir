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
