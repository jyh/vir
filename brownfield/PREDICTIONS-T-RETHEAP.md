# PREDICTIONS — STATUS-vir row 817: T's opt-in `--ret-heap` (G7 for a never-freed heap-cap region)

Pinned 2026-12-06 by the 195th vir head on local branch `brownfield-layer`, BEFORE the selftest arm or any change to
tools/llvm2s1.py (T at dcd2a153). Row 816's finding (RESULTS-T-INTAG IT6): on sudo's W twins T's next refusal is the RETURN,
`set_cmnd` returning `user_args` (a heap pointer) or NULL. Every statement of a result on set_cmnd names the helm's condition
(@130,049,419): under `--in-tag` the caller's pointer array holds tags, not addresses, so the program is not byte-for-byte
sudo's caller.

## The change (the object)
- `translate(…, retheap=False)`; CLI `--ret-heap`. Off by default: every other output unchanged.
- G7 (the `ret` handler) takes a returned pointer into a PARAMETER region as `pair (bool true) o` (NULL `pair (bool false) 0`
  through a nullable slot). Under `retheap` it also takes one into a HEAP-CAP region, in the same form, and the same one-region
  rule. **The soundness condition:** `--heap-cap` emits nothing for `free`, so a pointer returned after a free would dangle
  unseen; under `retheap` T REFUSES any function that calls `free`. `info['ret_region']` names the heap region; the Lean header
  carries a RET-HEAP line that says it is never freed.
- Selftest arm **A32**, written and run RED on the unchanged T first; expected values from the NATIVE binary (A13's form):
  probes/retheap/rh_native.c (ASan -O0) on cases.txt writes rh.native.txt: `NULL`, `BYTE v` (the byte at the returned pointer;
  the fixture writes i + 10 at b[i], so v − 10 is the offset), or `END` (k = n, one past the end, formed and not read).

## Fixtures (probes/retheap/, probes/sudo/CMD.txt's O0 command; 0 home paths)
- `rh.c`: NULL when n ≤ 0, else `b = malloc(n)`, b[i] = i + 10, `return b + k`. Unchanged T at `--layer --no-default
  --cap-var --heap-cap`: `REJECTED … a pointer used as a value`.
- `rh_free.c`: malloc, then `free(b)` when n > 0, then `return b` (dangling). Unchanged T: the same rejection.

## Predictions
| id | prediction |
|---|---|
| RH1 | **A32 RED on T at dcd2a153** (it calls `translate(…, retheap=True)`, which that T does not take), GREEN after; every other arm passes before and after (`0 arms failed`). |
| RH2 | A32 GREEN after, under heapcap in modes {}, {layer, capvar}, {layer, nodefault, capvar}, and the last with the hardened three: (a) without retheap both fixtures are rejected, "a pointer used as a value"; (b) on all 8 native rows, NULL ↔ the term returns `pair (bool false) 0`, BYTE v ↔ `pair (bool true) o` with the heap cell at o holding v, END ↔ `pair (bool true) n`; (c) rh_free under retheap is REFUSED by a message naming `free`; (d) `info['ret_region']` is rh's heap region and the Lean text carries the RET-HEAP line. |
| RH3 | Three mutants, each red at A32 and at no other arm: R1 the free refusal dropped; R2 a heap region admitted without the flag; R3 a heap return's offset replaced by 0. |
| RH4 | `tools/t_unchanged.py` T@dcd2a153 vs the new T (2^6 modes, heapcap never set): **0 differences**. Its `--new-kw` control CANNOT fire here (the flag acts only with heapcap, which t_unchanged does not vary), so the control is a census instead: over every object and probe `.ll` in mode (layer, nodefault, capvar, heapcap), with vs without retheap, the outcome differs on **exactly two files, rh.O0.ll and rh_free.O0.ll** (the W twins need `--in-tag` and stay rejected earlier without it). |
| RH5 | **T's verdict on both W twins** at `--layer --no-default --cap-var --heap-cap --out-tag --gep-chain --in-tag 2 --ret-heap`, the 8 subsets of the hardened three each: **ACCEPTED in all 16**, `ret_region` the malloc's region `call` in both. |
| RH6 | Budget: 0 logs. No file that existed before this pin is modified except tools/llvm2s1.py (+ CMD notes). |

## What would show this file wrong
A32 green on the unchanged T; a native row where T's pair or byte differs; a surviving mutant; any t_unchanged difference; a
census difference outside the two fixtures; RH5 wrong in either direction (a refusal after the return names a construct this
pin did not read, as rows 815 and 816 each did once).
