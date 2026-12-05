# PREDICTIONS — STATUS-vir row 730: T's opt-in `--poison-join` (PRICE-T-TRUST ADDENDUM 2's remedy)

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE the selftest arm or any change to
tools/llvm2s1.py (T at 736ada1, unchanged since). No Lean before the T change; one Lean probe after it.

## Why
ADDENDUM 2 measured that the S2-B checker refuses a hardened (`--poison`) term for one reason: poison's range test fails to
`FAULT = .app (int 0) (int 0)` (llvm2s1.py:82), which no typing derivation covers. Row 558 solved the same problem for `--movechk`
with a STATEMENT: `letE (ite c (ret 0) (load [cap, bad]; ret 0)) rest`. This row gives poison that form.

## The change (the object)
- `translate(…, poison_join=False)` and the CLI flag `--poison-join`; `poison_join` implies `poison` (as `movechk_join` implies
  `movechk`, :305).
- At the two i8 load sites that test a poisoned value (:616, layer mode; :822, plain mode), under `poison_join` the test becomes
  `letE (ite (0 ≤ v ∧ v ≤ 255) (ret 0) (load [cap, −1]; ret 0)) rest`, after the load binds v and before ONE copy of the rest. The
  array-initialising stores (:731, :739) are unchanged.
- `info['poison_join'] = True` only when the flag is set, so every other output is unchanged.
- Selftest arm **A25**, written and run RED on the unchanged T first.

## Predictions
| id | prediction |
|---|---|
| PJ1 | **A25 RED on T at 736ada1** (it calls `translate(…, poison_join=True)`, which that T does not take), GREEN after the change; every other selftest check passes before and after (the selftest's own line: `0 arms failed` after). |
| PJ2 | A25's checks, each GREEN after: (a) probes/uninit/read_unwritten under `poison_join` FAULTS at the read, by `index fault` (the load at −1), where plain `poison` faults by `canonical fault`; (b) A9's green program (sum_copy, n ∈ {5, 99, 0, −3}) gives the same results as under `poison`; (c) plant_R1 at n = 16 still faults; (d) no accepted object's term in the chain mode (layer, no-default) with `poison_join` contains `FAULT`. |
| PJ3 | `tools/t_unchanged.py` (T at 736ada1 vs the new T, every object and probe `.ll`, all 2^6 existing modes): **0 differences**. |
| PJ4 | Acceptance does not move: over the 25 object `.ll` files, the chain mode with `poison_join` accepts the same 20 as the chain mode (tools/harden_capvar.py's form). |
| PJ5 | **The Lean probe** (attempts/HardenZvProbe3.lean, T's own `--poison-join` output for cares_size_fixed at row 722's chain flags, spliced by script): `wfB 1`, `fnOk`, `ok2` true, `wfB 0` false, and the S2-B checker **true**. `saltbuild EXIT=0`. |
| PJ6 | Budget: ≤ 3 logs. No file that existed before this pin is modified except tools/llvm2s1.py: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists exactly that one file. |

## What would show this file wrong
A25 green on the unchanged T (the arm cannot fail); any t_unchanged difference (the flag leaked into an existing mode); a
`FAULT` left in a `poison_join` chain term; the checker false on T's own `--poison-join` output (then the shape is not the only
obstacle, and ADDENDUM 2's diagnosis was incomplete); an object whose acceptance moves.
