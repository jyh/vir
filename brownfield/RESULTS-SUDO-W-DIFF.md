# RESULTS — STATUS-vir row 818: T's term against the native binary, sudo `set_cmnd`'s W twins (PREDICTIONS-SUDO-W-DIFF, pin 2fb642d1)

Scored 2026-12-06 by the 195th vir head on local branch `brownfield-layer`. Python + native, 0 logs. **6 of 6 HOLD.**
**Every statement here carries the helm's condition (@130,049,419): T's term reads the caller's pointer array as TAGS (0 NULL,
j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.** The native side
runs the same W twin (D4 isspace macro, D7 strlen loop) on real pointers; the allocator is heapcap's trusted one.

| id | verdict | measured (tools/sudo_w_diff.py, kept as object-SUDO/T818-w-diff.out) |
|---|---|---|
| WD1 | **HOLDS** | 13 value rows × 2 modes = 26 runs AGREE: NULL ×2 (no arguments) and 11 strings byte for byte, among them `a\b` → `ab`, `a\ b` kept, `\\` → `\`, the empty argument, two orders and a repeat. |
| WD2 | **HOLDS** | 4 ASan rows × 2 modes AGREE on region and offset: a string with no NUL (s1 at 2 of 2), the array with no NULL (NewArgv at 24 of 24 bytes = cell 3 of 3), and the two CVE rows below. |
| WD3 | **HOLDS: the CVE's refutation is the WALK, not the tag array.** | On 1.9.5p1 (unescape_w), `a\` and `\` as the argument: native ASan `heap-buffer-overflow READ at 3 of a 3-byte region` / `at 2 of a 2-byte region`; T `load index fault p=100 i=3` / `i=2`: s1, one past its NUL, the same site, in both modes. Not NewArgv, not the dispatch's (s1, −1). On 1.9.5p2 the same two inputs return `a\` and `\ xyz`. The helm's WRONG IF does not fire. |
| WD4 | **HOLDS** | The 2 T-only rows (tag 3) × 2 modes: `load index fault p=100 i=-1`, the dispatch's else. |
| WD5 | **HOLDS** | 42 runs, every one done or stuck; none exhausted the 100,000-step fuel. `rows 21, runs 42, agree 42, differ 0`, rc 0. |
| WD6 | **HOLDS** | 0 logs; no pre-pin file modified (the CMD note aside). New: tools/sudo_w_diff.py, tools/sudo_w_diff_mutants.py, T818-w-diff.out. |

## The comparator can fail (beside the green, not from it)
tools/sudo_w_diff_mutants.py on two mutants of the current T: X0 (identity) `agree 42, differ 0`; **M1** (the dispatch's else
reads (s1, o)) `differ 4` (the T-only rows run on); **M2** (tag j reads s_(K+1−j)) `differ 30` (strings swapped).

## What this establishes, and what it does not
- Before any Lean: on 21 inputs, T's term for sudo's set_cmnd computes what the W-twin binary computes, and faults where it
  faults, at the same byte, including CVE-2021-3156's read past the NUL on 1.9.5p1 that 1.9.5p2 does not make.
- It is a differential on chosen inputs, not a proof. Next is the price's step 2: the S2-B stages (statics, typed lift,
  CV0/CV) by the existing generators, then the L2 value and safety proof of the fixed file and the refutation of the unfixed
  one at the CVE's input.
- Native heap overflows on the WRITE side (the real exploit writes past user_args) are not reached here: ASan stops the
  unfixed run at the first bad READ, as T does.
