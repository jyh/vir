# STATUS-vir row 541: sudo's unescape loop (CVE-2021-3156) — the intake census (no T change, no proof)

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`. The survey item is candidate 3 of paper's O111 survey
§7 (seat brief of 2026-12-01, the survey, line 182), in the campaign's own order "1, then 2, then 3". It is the only candidate
with a real red arm and a real human fix: NVD calls it "an off-by-one error that can result in a heap-based buffer overflow" via an
argument ending in a single backslash, fixed in 1.9.5p2.

## The object (object-SUDO/, re-driven by extract.py)
- **Vulnerable:** sudo-project/sudo tag SUDO_1_9_5p1 (commit 8a0373679a24), `plugins/sudoers/sudoers.c`, blob d6eddd00
  (`git hash-object` agrees with the forge).
- **Fixed:** tag SUDO_1_9_5p2 (commit 0ce657ca6ded), blob 20f760bc. Both were fetched 2026-12-01 by `gh api` (raw), and both are
  kept whole as `*.upstream`.
- **The licence:** ISC. The notice, lines 1–21, is kept in every extracted file.
- **What the fix changes in the loop:**
  - the unescape test gains `from[1] != '\0'`;
  - two room checks, `size - (to - user_args) < 1`, come before each store;
  - the shell branch also requires MODE_RUN (outside the loop).
- **The extraction** (`extract.py`, mechanical, refusing any other blob): set_cmnd's "set user_args" block in shell mode, as
  `char *unescape_args(char **NewArgv)` (p1, 53 lines) and `unescape_args_fixed` (p2, 61 lines). The upstream lines are verbatim
  except three declared changes:
  - D1: logging and the debug return become `return NULL;`;
  - D2: the function is the shell branch only;
  - D3: `user_args` is a returned local.
- **IR:** strlcpy's -O0 command, run from the object directory; 0 home-path lines in either `.ll`.

## T at 3359825, last changed 17d563d, unchanged at HEAD (tools/t_modes.py: 8 modes × movechk off/on)
**REJECTED in all 16 runs, on both files, at the same place:** `ptr slot av holds add.ptr, which is not a region base`
(object-SUDO/T-unescape.out, T-unescape_fixed.out). This is the shape READ-536 (3) found by mutation: a gep of a parameter stored
into a slot. T stops at its first refusal, so the rows below that it never reaches are READ from the IR and from T's rules.
**They are not measured.**

## The constructs, read against T
| construct | in the extraction | T today |
|---|---|---|
| **G1: memory that holds POINTERS.** `char **NewArgv`; `*av` loads a pointer from memory; `av++` walks an array of pointers. | both files: the sizing loop and the copy loop's `from = *av` | **outside L2, not just T.** An L2 cell holds an Int, never a cap (the spike's brief, §1). This is an object change, which the brief routes to him as a fork, never an edit. |
| **G2: calls into libc.** `strlen` (sizing), `malloc(size)`, `isspace` (the unescape test) | 3 calls per file | **refused.** T has no call rule (selftest arm A8: `malloc_free_use` and `free_realloc` are refused for holding a call). |
| G3: a slot that starts at a nonzero gep of a parameter (`av = NewArgv + 1`) | both files | **refused:** the first refusal above |
| G4: `from[1]`, a load at +1 through a moving slot's pointer, never stored back | both files | not reached; T's slot_ptrs rule reads such a gep as one index from (region, offset) |
| G5: `*--to = '\0'`, a gep of −1 stored back, then a store | both files | not reached; C1 moves a slot by a constant gep |
| G6: `size - (to - user_args) < 1`, a pointer difference within user_args, then an unsigned compare | fixed file only | not reached; C5 (row 535) covers the difference; `icmp ult` is layer mode |

## What it means for the row
- **As extracted, the object needs G1**, an object change, and G2 (three external functions).
- **The bug does not need either.** It is in the inner loop over ONE argument: `from++` past a final backslash lands on the NUL,
  `*to++ = *from++` copies it and steps past it, and `while (*from)` reads on beyond the argument while `to` writes on beyond
  `user_args`.

## Default (taken unless a word comes; reversible): a NARROWED object, before any T change
`unescape_one(char *user_args, size_t size, char *from)`, built from the same upstream lines:
- the copy loop's body for ONE argument, verbatim;
- the caller's buffer and size as parameters (the caller's precondition stands for sizing: size = strlen(from) + 1);
- `isspace` inlined as the C locale's definition (`c == ' ' || (c >= '\t' && c <= '\r')`), a declared change D4.

It keeps both halves of the bug (the read past the argument and the write past the buffer) and the fix's two changes. It needs no
G1 and no G2. The full argv object stays recorded here as a fork: G1 is his, and it is not taken.

**What the narrowed object should show (to be pinned as predictions before any T change or proof):**
- T accepts both narrowed files, after at most the G3/G4/G5 rules;
- the fixed file's safety triple closes, under size = strlen(from) + 1 and from terminated in its region;
- the vulnerable file's triple is REFUTED by a witness argument ending in one backslash, with the fault at the read one past the
  argument's region;
- the maintainers' two changes are each needed: a mutant fixed file with either change removed is refuted.

**What would show this survey wrong:** an extraction that differs from the upstream lines by anything beyond D1–D4, or a narrowed
object on which the vulnerable file's fault does not occur.
