# PREDICTIONS — STATUS-vir row 818: the differential of T's term against the native binary, sudo `set_cmnd`'s W twins

Pinned 2026-12-06 by the 195th vir head on local branch `brownfield-layer`, BEFORE T's term is run on any row (T at a60d55d0,
unchanged). Python + native, 0 logs. The oracle is written: object-SUDO/w_native.c (an ASan -O0 driver linking both W twins),
w_cases.txt (21 rows), run_w_native.py → w.native.txt. **Every statement of a result here names the helm's condition
(@130,049,419): T's term reads the caller's pointer array as TAGS (0 NULL, j the caller's string s_j), not addresses, at x86
too, so the program is not byte-for-byte sudo's caller;** the native side runs the W twin (D4 isspace macro, D7 strlen loop)
on real pointers.

## The comparison (tools/sudo_w_diff.py, written after this pin)
For each row: T's term for the row's release (p2 = unescape_fixed_w, p1 = unescape_w) at `--layer --no-default --cap-var
--heap-cap --out-tag --gep-chain --in-tag 2 --ret-heap`, in two modes (plain, and + the hardened three), run by T's interpreter
on: NewArgv = the AV tags (one cell each), s1 and s2 = the bytes, and the heap region `call` of the size the sizing loop asks
(Σ (strlen + 1) over the arguments, heapcap's contract; 0 when a string has no NUL, a row that faults before the malloc).

## Predictions
| id | prediction |
|---|---|
| WD1 | On every value row (13: NULL ×2, STR ×11), both modes: T returns `pair (bool false) 0` for NULL; for STR, `pair (bool true) 0`, and the heap cells from 0 to the first 0 equal the native bytes. |
| WD2 | On every ASan row (4), both modes: T is stuck by `load index fault` in the SAME region (matched by its size: s1, s2, or NewArgv, whose 8-byte pointers are one cell each) at the SAME offset (NewArgv's byte offset / 8). |
| WD3 | **The helm's WRONG IF, re-read here** (owed at row 816's red-first, but the refutation could run only once T accepted the function, row 817): on the two CVE rows (p1, an argument ending in a backslash), T's fault is the WALK past the string's NUL, a read of s1 at offset = its length, the site ASan reports natively, and not NewArgv and not the dispatch's (s1, −1). On the same two inputs p2 returns a value (rows 9 and 10). So the refutation does NOT turn on the array's representation. |
| WD4 | On the 2 T-ONLY rows (tag 3), both modes: stuck by `load index fault` at (s1, −1), the dispatch's else. |
| WD5 | Every run ends (done or stuck); none exhausts the interpreter's 100,000 steps. 21 rows × 2 modes = 42 runs, all agreeing. |
| WD6 | Budget: 0 logs. No file that existed before this pin is modified (CMD notes aside). |

## What would show this file wrong
Any row where T's NULLness, bytes, fault region or fault offset differs from the binary's (a mistranslation, or a deviation
that is not where it is declared); a CVE fault at NewArgv or at (s1, −1) (then the tag form hides or moves the bug, and the
object fork goes to the Captain, the helm's WRONG IF); a fuel exhaustion (then a step bound, not a verdict).
