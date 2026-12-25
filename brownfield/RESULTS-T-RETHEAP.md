# RESULTS — STATUS-vir row 817: T's `--ret-heap` (PREDICTIONS-T-RETHEAP, pinned at 3f57090a)

Scored 2026-12-06 by the 195th vir head on local branch `brownfield-layer`. Python only, 0 logs. **5 HOLD, 1 HOLDS WITH A
DISCLOSED DEVIATION (RH2: mode {} out of the fixture's reach).** Every statement here about sudo's `set_cmnd` carries the helm's
condition (@130,049,419): under `--in-tag` the caller's pointer array holds tags, not addresses (at x86 too), so the program T
reads is not byte-for-byte sudo's caller.

| id | verdict | measured |
|---|---|---|
| RH1 | **HOLDS** | A32 written first and run on the unchanged rule: `1 arms failed`, the one line `A32 raised TypeError("translate() got an unexpected keyword argument 'retheap'")`. After the rule: `0 arms failed`, rc 0. |
| RH2 | **HOLDS in the three layer modes; mode {} NOT RUN (disclosed)** | The pinned fixture rh.c writes `(char)(i + 10)`, a `trunc i64 to i8`, which T's default (non-layer) subset refuses: my fixture, not the rule. A32 now CHECKS that refusal in {} and runs (a)-(d) in {layer, capvar}, {layer, nodefault, capvar} and the last with the hardened three. Read beside the green (scratch peek, hardened chain mode): all 8 native rows agree: NULL ×2 ↔ `pair (bool false) 0`; BYTE 10/11/13/10 ↔ `pair (bool true) o` with the heap cell at o holding the byte; END ×2 ↔ `pair (bool true) n`. rh_free under retheap: refused, naming `free`. `ret_region` = `call`; the RET-HEAP line present. sudo's chain is layer-only, so the deviation costs the route nothing. |
| RH3 | **HOLDS** | tools/t_retheap_mutants.py: R0 (identity) rc 0, 0 failing; **R1** (free refusal dropped) 3 failing checks; **R2** (heap admitted without the flag) 2; **R3** (a heap return's offset replaced by 0) 12; each red at **A32 only**. |
| RH4 | **HOLDS** | t_unchanged T@dcd2a153 vs the new T: `files 87, runs 5568 (old: 3040 accepted, 2528 rejected), differ 0`. The census control (tools/t_retheap_census.py, mode layer + nodefault + capvar + heapcap, without vs with retheap): `files 87, differ 2: probes/retheap/rh.O0.ll, probes/retheap/rh_free.O0.ll` (REJ → ACC; REJ → REJ naming free), exactly the pinned two. |
| RH5 | **HOLDS** | tools/t_where_w.py `--ret-heap` (kept as object-SUDO/T817-w-verdict.out): **both W twins ACCEPTED in all 16 runs** (the 8 subsets of the hardened three each); `ret_region` `call` in both. Without `--ret-heap` the row-816 run reproduces byte for byte (cmp against T816-w-verdict.out). In the hardened chain mode: unescape_fixed_w 29 blocks, its Lean text 57,829 bytes; unescape_w 24 blocks, 48,526 bytes; each header names C2's one assumption (`%call` non-null), IN-TAG (the cells of NewArgv; tagged slot `from`) and RET-HEAP. |
| RH6 | **HOLDS** | 0 logs. Pre-existing files changed: tools/llvm2s1.py, tools/t_where_w.py (an opt-in flag; its old run byte-identical), object-SUDO/CMD.txt (notes). New: tools/t_retheap_mutants.py, tools/t_retheap_census.py, T817-w-verdict.out. |

## What this changes
- **Step 1 of PRICE-SUDO-SETCMND-B §4 is DONE:** T accepts sudo's `set_cmnd` (both releases) at the c-ares flags + `--in-tag 2
  --ret-heap`, under three declared deviations beside C2's: the pointer array holds TAGS (the helm's condition), and the W twin's
  D4 (isspace, the C locale's macro) and D7 (strlen as a loop). The trust is heapcap's (the allocator returns a fresh region of
  the size asked; the NULL path is outside the contract).
- **Next (row 818, before any Lean):** the differential. T's term against the native -O0 ASan binary of each W twin on the same
  inputs (strings as caller regions, the array as tags natively as real pointers): the returned buffer's bytes on the fixed
  release, and on the unfixed release the CVE's input (an argument ending in a backslash) where ASan reports an overflow and
  T's term must FAULT. A mistranslation is caught there, not by T.
