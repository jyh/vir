# STATUS-vir row 541: the narrowed sudo object (CVE-2021-3156) at T's intake and natively — predictions, pinned BEFORE any run

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`.
**When this file is committed:**
- the narrowed object exists (cd6eb4f: unescape_one.c from SUDO_1_9_5p1, unescape_one_fixed.c from SUDO_1_9_5p2, and the fix's
  two mutants m1 and m2, each with its O0 IR);
- T has NOT been run on any of the four, and T is unchanged (last change 17d563d, identical at HEAD);
- no native harness exists and nothing has been compiled natively.

Every T prediction below was READ from the four `.ll` files and T's source (tools/llvm2s1.py). The writer is also the builder. No
Lean in this row: the triples are priced after this file is scored.

## The four files (object-SUDO/, extract.py D1, D3–D5)
| file | the unescape test | the two room checks |
|---|---|---|
| unescape_one (p1, vulnerable) | `from[0] == '\\' && !isspace(from[1])` | absent |
| unescape_one_fixed (p2) | `from[0] == '\\' && from[1] != '\0' && !isspace(from[1])` | present |
| unescape_one_m1 (p2 minus `from[1] != '\0'`) | as p1 | present |
| unescape_one_m2 (p2 minus both room checks) | as p2 | absent |

## The predictions
| id | prediction |
|---|---|
| SI1 | **T at HEAD refuses p1 and m2 in all 16 runs** (tools/t_modes.py: 8 modes × movechk off/on) **at the return**, with the message `a pointer used as a value`. That is **G7, a returned pointer**, which no earlier row has had. Every earlier instruction in program order is accepted. T-unescape_one.out and T-unescape_one_m2.out are byte-identical. |
| SI2 | **T at HEAD refuses p2 and m1 in all 16 runs at block `if.end`'s pointer difference**, with the message `pointer difference on a region of None (only i8 cells, where a byte is an element): %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast`. The cause is **G6a, an ORDER defect in T, not a new construct.** T fixes a region's element type at its first access in PROGRAM order (`elem_ok`). user_args's first access is if.end23's store, which comes after if.end, so its type is still None at the difference. The difference itself is C5's shape (row 535). T-unescape_one_fixed.out and T-unescape_one_m1.out are byte-identical. |
| SI3 | **G3, G4 and G5 are NOT refusals on any of the four files.** G3 does not occur: `to = user_args` is a C4 copy, and no gep of a parameter is stored. G4 (`from[1]`) is already accepted, by C1's slot_ptrs rule. G5 (`*--to = '\0'`) is also accepted: C1's self-move by −1, then a store through the gep's value. **So SURVEY-SUDO's "T accepts both narrowed files after at most the G3/G4/G5 rules" is FALSE as written.** What the narrowed object needs instead (read, not measured; scored when T changes): G6a, G7, and, for p2 and m1 only, **G8: `store ptr null` into the retval slot** (`return NULL;`, refused as `operand 'null'`). With those three: p1 and m2 are accepted in all 16 runs, and p2 and m1 in the 8 layer runs. In the 8 non-layer runs, p2 and m1 are still refused at `%sub = sub i64 %14, %sub.ptr.sub`, the wrapping `size - (to - user_args)` without nsw (`sub without nsw/nuw`). strlcpy's non-layer modes stop the same way. |
| SI4 | **Natively, under AddressSanitizer** (an axis independent of T), with both buffers malloc'd at exactly their lengths (Lf for from, Lu = size for user_args), each witness in its own process. The matrix is in the next table. |
| SI5 | **The claims to price next, each predicted here.** (a) **p2's safety triple closes with NO sizing equation.** Its hypotheses are: size ≤ Lu (size read as size_t), and a zero byte in from's region (hnul, the term's byte reading). The room checks bound every write, and `from[1] != '\0'` keeps every read at or before from's first zero. (b) **m2's triple closes under the caller's sizing** Lu ≥ L + 1, where L is from's least zero (sudo's sizing loop gives size = strlen + 1). It is REFUTED without that sizing (W3). (c) **p1 and m1 are refuted in the term by W1**, at the read `from[2]`, one past from's 2-cell region. **p1 is also refuted by W2, at the WRITE `user_args[2]`.** |
| SI6 | **Therefore SURVEY-SUDO's "each of the fix's two changes is needed" is half FALSE as written.** `from[1] != '\0'` is needed under the caller's sizing: m1 fails W1. The room checks are needed ONLY when that sizing is dropped: m2 passes W0–W2 and fails W3 alone. In sudo's own caller, which sizes user_args from the same strings, the room checks are defence in depth. |

## SI4's matrix (native, `-fsanitize=address -O0`; the outcome of each file on each witness)
| witness | from's bytes (Lf) | size = Lu | p1 | p2 | m1 | m2 |
|---|---|---|---|---|---|---|
| W0 (control) | `x\yz` NUL (5) | 5 | `xyz` | `xyz` | `xyz` | `xyz` |
| W1 (the CVE's shape) | `\` NUL (2) | 2 | **READ** overflow, from + 2 (0 bytes after from's 2-byte region) | returns `\` | **READ** overflow, from + 2 | returns `\` |
| W2 (sudo's contiguous argv: bytes after the NUL) | `\` NUL `AAAAA` (7) | 2 | **WRITE** overflow, user_args + 2 (0 bytes after user_args's 2-byte region) | returns `\` | returns NULL (the second room check) | returns `\` |
| W3 (sizing dropped) | `a` NUL (2) | 1 | **WRITE** overflow, user_args + 1 | returns NULL | returns NULL | **WRITE** overflow, user_args + 1 |

"Returns `s`" means: no report, and user_args holds s then a NUL. A READ or WRITE is ASan's first report, of size 1, in the named
allocation; the harness prints both buffers' address ranges before the call, and those ranges decide which allocation is named.

## How it is measured
- **T:** `python3 -I tools/t_modes.py tools/llvm2s1.py object-SUDO/<f>.O0.ll > object-SUDO/T-<f>.out`, for each of the four files.
- **Native:** a harness `object-SUDO/main_sudo.c` and a runner `tools/run_asan_sudo.py`. Both are committed BEFORE their first run.
  The runner builds each file with the harness, runs W0–W3 per file, and classifies each run from ASan's own report line and the
  harness's address line. Its classification is never typed.
- No T change, no Lean and no build in this file's scoring.

**What would show the narrowing wrong:** p1 silent natively on W1 or W2 (then the narrowed object does not keep the bug), or a T
refusal earlier in program order than SI1/SI2 name (then the reading of T is wrong, and SI3's list with it).
