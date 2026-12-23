# RESULTS — STATUS-vir row 737: T's opt-in `--movechk-formed` (PREDICTIONS-T-MOVEFORM, pinned 764936d)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the measurements and the pin (764936d); selftest arm
A26 written and run RED on the unchanged T (fac1933); the change with its readings, the Lean probe and ADDENDUM 1 (80ba95c); the
probe bf-506.

**Adler's F1 class is closed for new intakes, and it was smaller than PRICE-T-TRUST said.** Measured first: of a pointer formed out
of its region and never stored, T already REFUSES the in-register round trip (`*(p + 20 - 19)`: a gep of a gep) and a compare with
another pointer; a formed pointer stored into a slot is probed by `--movechk`. What T accepted unchecked were three ESCAPES of a
register-formed pointer: a `ptrtoint` into a difference, a `ret ptr`, and a null compare. `--movechk-formed` probes the formed
pointer at each, with the store probe's own statement, so a formed offset outside [0, R] faults there. No object in the corpus has
such an escape (every `ptrtoint` there reads a pointer from a slot), so the flag changes no committed or queued term.

| id | measured | verdict |
|---|---|---|
| MF1 | Before the change: `llvm2s1 selftest: 1 arms failed`, A26 only (`TypeError`: no `movechk_formed`), every other check passing (logs/t-selftest-A26-red.out). After: `0 arms failed` (logs/t-selftest-A26-green.out). | **HOLDS** |
| MF2 | A26 green after, over the 13 fixtures × 8 modes × both movechk forms, each fixture's formed offset read from its C source: the refused fixtures refused with the flag, `mc_fslot` faulting as before, the `_edge` twins and every fixture without the flag unchanged, and exactly `mc_fdiff`, `mc_fret`, `mc_fnull` newly faulting at `load index fault p=0 i=19`. | **HOLDS** |
| MF3 | `tools/t_unchanged.py` old T (fac1933, `cmp` with the scratch copy) vs new, flag off: `files 77, runs 4928 (old: 2944 accepted, 1984 rejected), differ 0`. Control `--new-kw movechk_formed=True`: `differ 320`, files that differ EXACTLY the six predicted `probes/movechk_formed/mc_{fdiff,fdiff_edge,fnull,fnull_edge,fret,fret_edge}.O0.ll`; no object file. | **HOLDS** |
| MF4 | `tools/t_moveform_accept.py`: `files 25, pairs 50 (accepted 40, rejected 10), accepted pairs identical 40, bad 0`: the same 20 ACCEPTED in both movechk forms with and without the flag, every term byte-identical; the 5 REJECTED are row 730's five. | **HOLDS** |
| MF5 | `tools/t_moveform_mutants.py` (three one-site mutants, each in a scratch mirror): ptrtoint → `8 arms failed`, A26 only, naming only `mc_fdiff`; icmp-null → 16, A26 only, only `mc_fnull`; ret → 16, A26 only, only `mc_fret` (logs/t-moveform-mutants.out). | **HOLDS** |
| MF6 | bf-506 (attempts/MoveFormedProbe.lean, audit): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the formed-probe term `(true, true, true, false, true)`; the flag-off control the same. | **HOLDS** |
| MF7 | 1 log (bf-506) against the bound 3. `git diff --name-only --diff-filter=MDR 764936d^..HEAD -- '*.lean' tools/` lists exactly `brownfield/tools/llvm2s1.py` (and over every path, the same one file). | **HOLDS** |

**7 of 7 HOLD.**

## What it says, and what it does not
- **For new intakes:** the hardened mode is now `--poison-join --movechk --movechk-formed` (T's usage text says so). Under it, every
  pointer T's term computes is checked against C's one-past-the-end rule where it can matter: at its access (a load or store
  bounds itself), at its store into a slot (`--movechk`), or at its escape (`--movechk-formed`); every other use is refused. That
  sentence rests on a TEXT READ of T's eight acceptances of a pointer operand (PREDICTIONS-T-MOVEFORM), not on a proof about T.
- **For the corpus:** nothing changes (MF3, MF4). The residue was never live in a committed object, so no existing proof assumed it.
- T stays untrusted; the differentials remain samples. PRICE-T-TRUST's option C (a semantics of T's subset and per-function
  translation validation) is unchanged in kind; its F1 entry is now a closed shape for hardened intakes, as the zero fill is.
- `--movechk-formed` is OFF by default (row 733's decision: recorded commands reprint byte for byte).
