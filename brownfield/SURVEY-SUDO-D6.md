# STATUS-vir row 548: sudo's set_cmnd loop over SEVERAL arguments, without G1 — a survey, no code

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`, from the upstream lines
(object-SUDO/sudoers.c.SUDO_1_9_5p2.upstream:958–991, the 1.9.5p1 file at its matching lines), SURVEY-SUDO and T's rules
(tools/llvm2s1.py at a41be8e). Nothing is measured here; every row below is READ.

## Why this is a survey and not the next object
Rows 541–549 proved the narrowed loop: ONE argument, with the caller's buffer as parameters (D5). Lifting D5 as upstream has it
needs:
- **G1:** pointers held in memory (`char **NewArgv`, `from = *av`, `av++`). An L2 cell holds an Int, never a cap. SURVEY-SUDO
  routes this to the Captain as an object fork, and it is **not taken**.
- **G2:** calls into libc (`strlen` in the sizing loop, `malloc`). T refuses every call.

So the upstream outer loop is out of reach without his word. This note prices the one in-lane alternative.

## D6: the arguments packed in one region
The strings of sudo's argv lie contiguously in its own allocation, each with its NUL. W2 (`\` NUL `AAAAA`) already used that
layout to show the over-read entering the next argument. D6 makes it the object:
- from is ONE region holding k NUL-terminated arguments back to back, and k is a parameter. Arguments of length 0 are allowed.
- The av loop's header `for (to = user_args, av = NewArgv + 1; (from = *av); av++)` becomes `for (to = user_args; k != 0; k--,
  from++)`. The `from++` steps over each argument's NUL. That is a declared change, like D5's.
- The loop body is verbatim: the inner unescape loop, the fixed file's second room check, `*to++ = ' '`. So is the tail,
  `*--to = '\0'`.
- The sizing loop (`size += strlen(*av) + 1`) and `malloc` stay with the caller, as in D5. The caller's sizing becomes
  size = Σ (len_i + 1), which for a from holding exactly k arguments is from's whole length.

**What D6 keeps:**
- the bug as sudo had it: p1's `from++` past a final backslash reads the NEXT argument's bytes, which are inside from's region
  (as upstream, where they are inside argv's allocation), and the overflow is the WRITE past user_args;
- the fix's two changes;
- the separator spaces and the final NUL over the last one.

**What D6 drops:** the pointer array itself, so a bug in how av is walked cannot be seen.

## Read against T (a41be8e), not measured
| construct | D6 | T today |
|---|---|---|
| a counted outer loop, `k != 0; k--` on size_t | new | `icmp ne` and `sub` on i64 are in layer mode (rows 501, 535); not run on this shape |
| `from++` over the NUL between arguments | a moving slot moved by a constant gep | C1 (row 535), probed by `--movechk` (row 536) |
| the inner loop, the room checks, `*to++`, `*--to` | verbatim from the narrowed files | accepted for p1/p2/m1/m2 (rows 541–542) |
| the return of user_args | as the narrowed p2 | G7/G8 (row 542) |

**Prediction to pin before any code:** T accepts D6's p1 and p2 with NO new rule. If it refuses, the refusal is the next T row.

## What the proof would reuse, and what it would not
- **Reused:** the spec (`unesc`, `put`, `bsR`, `byt`, `isSp`), the read-backs, `put_snoc`, `room_ge`, and the route of the stage-3
  refutations.
- **Not reused:** the narrowed term's block lemmas (`u1V`, `u8V`), which are about its block numbers. The inner loop would be
  re-proved over D6's term with the same invariant, inside an outer invariant over the arguments.
- **The D6 value:** user_args = the arguments' unescapes joined by single spaces, then a NUL. NULL is returned when D is too small,
  with a counted prefix written.
- **A first price, before any code:**
  - safety 250–400 lines;
  - value 450–700 lines;
  - 10–20 builds;
  - the reds by TLRefute's route, with W2 now a two-argument witness.

## The two arms (for the bus, with the recommendation)
- **(A) D6 now:** an in-lane narrowing, declared like D5. It keeps the CVE's multi-argument over-read and the fix, and it
  needs no G1.
- **(B) Wait for G1:** the upstream object as written, after his ruling on pointers in memory.
- **Recommendation: (A).** It is reversible, it is in the lane D5 already set, and (B) can follow if he rules G1. The default
  proceeds on (A) on a branch: pin the prediction above, then extract D6 by script and run T.
