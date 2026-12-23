# RESULTS — STATUS-vir row 730: T's opt-in `--poison-join` (PREDICTIONS-T-POISONJOIN, pinned d9d482d)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: PRICE-T-TRUST ADDENDA 1–2 (the measurements that
found the one obstacle, a4d6b21 and 7f6a4de); the pin (d9d482d, 10:49:51); selftest arm A25 written and run RED on the unchanged T
(88fcbf7, 10:50:27); the change with its selftest, t_unchanged and acceptance readings (a1f3aba, 10:51:39); the Lean probe bf-472.

**A hardened term now enters the typed chain.** T's `--poison` already made an unwritten i8 read FAULT instead of returning L2's
zero fill (row 474), but its fault was `.app (int 0) (int 0)`, which no typing derivation covers, so no poisoned term could reach
the S2-B stages. `--poison-join` emits the same test as row 558's statement form, `letE (ite (0 ≤ v ≤ 255) (ret 0) (load [cap, −1];
ret 0)) rest`: typable, it faults by a load no region holds, and it copies no continuation. On T's own output for c-ares's size
function, the S2-B checker now reads TRUE.

| id | measured | verdict |
|---|---|---|
| PJ1 | Before the change: `llvm2s1 selftest: 1 arms failed`, A25 only (`TypeError`: no `poison_join`), every other check passing (logs/t-selftest-A25-red.out). After: `0 arms failed` (logs/t-selftest-A25-green.out). | **HOLDS** |
| PJ2 | A25 green after, all four checks: (a) read_unwritten faults by `index fault` (the load at −1); (b) sum_copy's n ∈ {5, 99, 0, −3} as under poison; (c) plant_R1 at n = 16 still faults; (d) no accepted object's chain term under `poison_join` carries `FAULT`, with the arm's control (some plain-poison chain term does carry it) also green. | **HOLDS** |
| PJ3 | `tools/t_unchanged.py` old T (88fcbf7) vs new: `files 64, runs 4096 (old: 2560 accepted, 1536 rejected), differ 0` (logs/t-unchanged-poisonjoin.out). | **HOLDS** |
| PJ4 | Over the 25 object `.ll` files, eight modes including chain + `poison_join` and capvar + `poison_join` + `movechk_join`: the same 20 ACCEPTED and 5 REJECTED in every mode (logs/harden-pj.out). | **HOLDS** |
| PJ5 | bf-472 (attempts/HardenZvProbe3.lean, T's own `--poison-join` term for cares_size_fixed at row 722's chain flags; 0 `FAULT` constants, one load at −1): `saltbuild EXIT=0`, 0 errors; `(true, true, true, false, true)`: `wfB 1`, `fnOk`, `ok2` true, `wfB 0` false, the S2-B checker **TRUE**; the plain control prints the same tuple. | **HOLDS** |
| PJ6 | 1 log (bf-472) against the bound 3. `git diff --name-only --diff-filter=MDR d9d482d^..HEAD -- '*.lean' tools/` lists exactly `brownfield/tools/llvm2s1.py`. | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- It says a poisoned term TYPES at the S2-B entry, for one program. It does not carry that term through S2-B's simulation, the
  x86 stage or a witness: those were proved for the plain term, and redoing them for the hardened one is the next price.
- `--poison-join` is OFF by default; every committed term is unchanged (PJ3). Option A1 (flipping T's defaults) is still not done.
- The safe-direction gain is for the read of a never-written i8 cell: under `--poison-join` it is a FAULT in a typable term
  instead of L2's zero fill. Adler's F1 shape (a pointer moved out and back) is NOT addressed here: `--movechk`, which the chain
  flags carry, checks a moved pointer only when it is STORED; one formed and never stored is not checked (RESULTS-T-MOVECHK).
- The checker is S2-B's typing DECISION (`checkT`); its soundness for the hardened term is row 722's `checkT_sound`, unchanged.

## Note (2026-12-05 12:12 PST, the 174th head): the F1 sentence above, superseded by row 737
"One formed and never stored is not checked" was incomplete: T REFUSES a formed pointer brought back in registers (a gep of a gep)
and a pointer compare; what it accepted unchecked were three escapes of a register-formed pointer (ptrtoint, `ret ptr`, a null
compare), and T's opt-in `--movechk-formed` now probes them (RESULTS-T-MOVEFORM, 7/7; PRICE-T-TRUST ADDENDUM 4). The verdicts
above do not move.
