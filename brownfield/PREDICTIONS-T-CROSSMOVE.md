# STATUS-vir row 708 step 2: T's CROSS-MOVE rule — predictions, pinned BEFORE any change to T

Written 2026-12-04 by the 164th vir head on local branch `brownfield-layer`. **When this file is committed:** tools/llvm2s1.py is
byte-identical to fc2918c's (row 708 step 1), which REJECTS object-CARES/cares_encode.O0.ll in 16 of 16 t_modes runs at
`ptr slot name.addr holds add.ptr60, which is not a region base` (the pre-pass, llvm2s1.py:482). The selftest arm and the rule
do not exist yet. This commit adds only this file, the four fixtures probes/crossmove/ (CMD.txt there) and the census tool
tools/cares_xm_native.py; every count below that describes the OLD T or the model was printed by a script, not typed.

## The rule (the design under test)
- A **cross move** is `store ptr %v, ptr %S` where S is a ptr slot, `%v = getelementptr … ptr %L, …` and `%L = load ptr, ptr %O`
  with O a ptr slot other than S (c-ares's `name = p + 1`). Today T accepts the two special cases only: the self move (O = S,
  row 531 C1) and the copy (`%v` is the load itself, row 535 C4).
- With the rule, a cross move makes S MOVING (one offset state component, as a self move does), and for the region pre-pass it is
  a COPY of O: S takes O's one region, resolved with row 535's copies (a slot that would hold two regions is REFUSED, as today).
- The emission is unchanged: a gep of a slot's loaded pointer is already `(region, offset + k)`, and a store into a moving slot
  already sets its offset from that pair.
- **Under movechk a cross move is PROBED, as a self move is** (a new offset made by arithmetic must lie in [0, R]); a copy and a
  base store stay unprobed. Without the probe, movechk would admit an out-of-range pointer made by a cross move in silence.

## The old side, measured on fc2918c's T (scratch census, 6 flags = 64 modes per file, t_unchanged's population)
- Population: 63 files (object*/*.ll + probes/*/*.ll, the four new fixtures included), 4,032 runs: 2,304 accepted, 1,728 rejected.
- A static scan for the cross-move store shape finds it in exactly 7 files: object-CARES/cares_encode, object-SUDO/unescape and
  unescape_fixed (sudo's whole function, `av = NewArgv + 1`), and the four fixtures. Each is REJECTED at the pre-pass
  (`… which is not a region base`) in 64 of 64 modes. Two more files reject with that message family (probes/temporal, a malloc
  result stored in a slot) and carry no cross move.

## Predictions
| id | prediction |
|---|---|
| XM1 | **Red first:** selftest arm A24 is written and committed BEFORE the rule, and on that commit's T `--selftest` FAILS with exactly **80** A24 lines (4 fixtures × 16 runs + cares_encode's 16 modes, one per run) and **no other arm** failing. |
| XM2 | With the rule, `--selftest` prints `0 arms failed`. |
| XM3 | `t_unchanged.py <arm commit's T> <rule's T>`: files 63, runs 4,032 (old: 2,304 accepted, 1,728 rejected), **differ 448**; the files that differ are **exactly the 7** above, each in 64 of 64 runs. Every other file's outcome is identical in every mode (exit 1, because of the 7). |
| XM4 | The 7 files' new outcomes, in all 64 modes: cares_encode ACCEPTED in the 32 layer modes and REJECTED in the 32 non-layer modes at `%conv31 = trunc i32 %24 to i8` (`outside the first subset`); sudo's unescape and unescape_fixed REJECTED at the NEXT ptr store, `ptr slot user_args holds call2, which is not a region base` (malloc, the probes/temporal family); xm_fwd, xm_out, xm_edge ACCEPTED; xm_two REJECTED with `ptr slot q holds two regions`. |
| XM5 | A24's values (cells Hs, region of 16; expectations walked from each fixture's C source): xm_fwd reads cells 5 + 6 in every run; xm_edge reads cell 15 in every run; xm_out reads cell 1 without movechk and is STUCK at `load index fault p=0 i=19` with it; each of cares_encode's 8 accepted layer terms encodes `ab.c`, `x`, the empty name and a 63-byte label as RFC 1035 labels (bytes and count) and returns -1 on a 64-byte label. |
| XM6 | `cares_xm_native.py OUTDIR`: 5,471 names (5,461 of length 0..6 over `a . \ 0xae`, 10 boundary), 10,942 cases. Native ASan and all 8 layer terms of T **agree with the model on every case**. The model's counts: at out = len + 2, DONE 3,514, DONE -1 1,957, FAULT **0** (the writer fills its room exactly on 570); at out = len + 1, DONE 2,944, DONE -1 1,957, FAULT **570** (a WRITE past `out`). |
| XM7 | `cares_xm_native.py OUTDIR --mutant-model` (label limit 64): every axis (native + 8 T terms) disagrees with the mutant model on **exactly the 6** cases it changes, and on no other. |
| XM8 | **Backward:** a mutant T with the rule but without the cross-move probe (the probe condition back to self moves only) reds A24 on exactly xm_out's 8 movechk runs (8 FAIL lines) and nothing else. |
| XM9 | The rule is ≤ 15 changed lines in `_translate` (the selftest and comments excluded). object-CARES/T-cares_encode.out stays fc2918c's record; the new verdict goes beside it (T-cares_encode-xm.out: 8 accepted, 8 rejected at the trunc). |

**What would show this file wrong:** a file outside the 7 whose outcome changes in any mode; a cross move that T accepts across
two regions; a movechk term that lets a cross move leave [0, R] without a fault; any disagreement in XM6; a row edited after the
rule is committed.
