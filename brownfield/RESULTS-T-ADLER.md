# STATUS-vir row 531: T learns adler32_z's three constructs — scored (PREDICTIONS-T-ADLER TA1–TA4)

Scored 2026-12-01 by the 115th vir head on local branch `brownfield-layer`. The predictions (2cd9def) precede every change to
T. The writer is also the builder. **A non-author read is OWED.** No Lean. Every figure reproduces from the scripts named.

| id | measured | verdict |
|---|---|---|
| TA1 | `tools/check_t_adler.py` on T at 2e88ea1: three REJECTED lines, one per construct. c1_move: `ptr slot p.addr holds incdec.ptr, which is not a region base`. c2_null: `a pointer used as a value` (the old icmp path). c3_nuw: `outside the first subset: … getelementptr inbounds nuw …`. On the row-531 T: three ACCEPTED, 8 of 8 values equal C's. The selftest carries them as A15–A17 and reads `0 arms failed`. The C1 mutant (below) fails 2 of them. | **HOLDS** |
| TA2 | `tools/diff_t_versions.py` (old T = 2e88ea1's, new T): 24 `.ll` files under object/ and probes/ × 8 modes = 192 runs, 112 accepted by the old T, **0 differ**. Control: with object-ADLER/adler32_z.O0.ll planted, 8 runs differ, rc 1. | **HOLDS** |
| TA3 | adler32_z.O0.ll in `--layer --no-default`: **ACCEPTED**, 31 blocks, ptr_slots `{buf.addr: buf}`, and `buf.addr`'s offset is a state component. `undef_passed`: `n` and `retval` on the edges into `if.then` and `if.end11`. These are placeholders for slots that some path leaves unstored. T accepted the function, so its must-define pass (row 470) found no READ of either slot that a store does not reach on every path; the placeholders are never read. | **HOLDS** |
| TA4 | `tools/diff/run_diff_adler.py` (seed 20261201): T's term under the reference interpreter against native adler32_z (adler32_z.c + main_adler.c, clang -O0): **400/400 agree**, including all 20 inputs with len in [5552, 6152]. A C1 MUTANT (a store of a gep on the slot does not move its offset; one line, by sed): **35/400 agree** (365 differ, 0 of the 20 long ones), rc 1. | **HOLDS** |

## The change (tools/llvm2s1.py)
- **C1:** a ptr slot that stores a gep of its OWN loaded pointer is MOVING. A pre-pass finds that shape exactly, so any other
  non-base store into a ptr slot is refused with today's message (the A8 malloc arms read `holds call` unchanged). A moving slot
  still holds one region, and its offset is a state component (`('off', slot)` in the layout). A store sets it; a load gives
  (region, offset); one gep from such a load is allowed (a GEP of any other GEP is still refused, arm 'GEP of a GEP').
- **C2:** `icmp eq/ne ptr p, null` on a region pointer reads false/true. This is T's assumption: the safety triple's
  precondition (a capability for `buf`) must carry it.
- **C3:** `getelementptr inbounds nuw` is read as `inbounds`. T's offset is exact, and the triple bounds it.

## What this does NOT claim
- That T is correct. T stays untrusted. The differential agrees on 400 inputs. A proof is about the term T prints, as before.
- That adler32_z is SAFE. That is row 530's triple, with C2's assumption as its precondition.

## Addendum 1 (2026-12-01, the 115th vir head): evidence's non-author read
evidence read b364ded cold (evidence's non-author read, bus @118,269,938). Its verdict is **CONCUR**: every verdict reproduces.
Its own C1 mutant gives 35/400 exactly. TA3's "never read" was re-read at the IR by a reader that does not use T: 0 paths read
`n` or `retval` before a store.
- **F1 (MED), taken as row 530's obligation, not a T change:** a moving slot lets a pointer leave its region and come back.
  The shape is `p += 20; p -= 19; return *p` on 16 bytes: the new T accepts it and reads cell 1, where the C is UB. Before C1,
  an out-of-bounds gep could fault only at its own load. adler32_z's moves stay in [0, len], so it is not affected. **Row 530
  states the bound beside "every load in [0, len)": every moving-slot offset stays in [0, len].** Its loop invariant implies it.
  [CORRECTED 2026-12-01 by the 117th head, evidence READ-530 F1 (MED): row 530 did NOT state it. The moving-offset bound is
  discharged at every loop-head entry inside the proof (each `jA` passes `0 ≤ o` and `o + … = len` by omega, kernel-checked),
  and `adler_safe` does not state it. The home is STATUS-vir row 536 (T emits a check when a moving slot is stored).]
- **Q2 (REC LOW), taken:** T now NAMES each folded null compare. `info['assumed_nonnull']` and the ACCEPTED line carry it
  (adler32_z: `%14 at if.end11:45`, the source's `if (buf == Z_NULL)`), and so does a line under the GENERATED header. All three
  appear only when T folded one, so every other output is unchanged. Re-measured:
  - the selftest reads `0 arms failed`;
  - old T (2e88ea1) against now: 0 differ;
  - T at b364ded against now, adler32_z planted: 4 differ, exactly adler32_z's 4 layer-mode runs, by the info key alone;
  - the GENERATED term below the new header line is byte-identical to b364ded's.
- **Q1 (REC), taken:** TA2's population adds object-ADLER/adler32_z_V2.nonuw.ll, the one row-529 file the old T accepts: 25
  files × 8 = 200 runs, 116 accepted by the old T, **0 differ**.
- **F2 (LOW), taken:** the differential adds three FIXED edge inputs after the random 400. `if (len)` is false at len = NMAX and
  2·NMAX, and the outer loop runs twice at 2·NMAX and 2·NMAX + 17: **403/403 agree** (23 of 23 with len ≥ NMAX).
- **F3 (LOW), recorded:** the C1 mutant is one line of tools/llvm2s1.py, the moving store
  `return go(ins, i + 1, env, dict(st, off=dict(st['off'], **{p: pv[2]})), lab)` replaced by `return go(ins, i + 1, env, st, lab)`.
- **F4 (LOW), taken:** object-ADLER/CMD.txt now names the T of each output.
- **The claim, stated as evidence's NOTE asks:** zlib.h documents a Z_NULL call ("len must be zero"). Row 530's claim will be
  "safe for every buf holding a capability of at least len bytes", not "safe".
