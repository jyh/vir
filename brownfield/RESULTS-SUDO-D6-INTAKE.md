# STATUS-vir row 548, arm (A): the D6 intake — results against PREDICTIONS-SUDO-D6-INTAKE (f900e89)

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`. extract_d6.py ran after f900e89, and so did the
compile (object-SUDO/CMD.txt's O0 command), T (a41be8e, unchanged) and T's interpreter (tools/sudo_d6_witness.py). Outputs:
object-SUDO/unescape_packed{,_fixed}.{c,O0.ll,cc.out}, logs/t548-*.out.

| id | measured | verdict |
|---|---|---|
| DI1 | Both files written (45 and 53 lines). Against extract.py's unescape.c / unescape_fixed.c, the loop lines differ by exactly the av header (`diff` over `for (to = user_args` … `*--to`: one `<`, one `>`, in each). | **HOLDS** |
| DI2 | Both compile, rc 0, 0 warnings. | **HOLDS** |
| DI3 | **T ACCEPTS both** in `--layer --no-default --movechk`, with no new rule: p1 has 13 blocks, p2 19. k.addr is a promoted scalar. The moving slots are from.addr and to, as in the narrowed files. | **HOLDS** |
| DI4 | **p2 HOLDS:** on V1 (`\` NUL `x` NUL, k = 2, size 4), user_args = [92, 32, 120, 0]. The trailing backslash is kept, because its next byte is NUL. Then come one space, x, and a NUL. The control V3 (`a` NUL `b` NUL) gives [97, 32, 98, 0]. **p1 is FALSE as written:** on the pinned V1, it sticks at `load index fault p=0 i=4`, the READ one past from's region (step 182), not a write past user_args. Nothing follows the second argument in V1. With sudo's following memory modelled (V2: the same arguments, then `AAAA` NUL in from's region), p1 sticks at `load index fault p=9 i=4`, to's probe of user_args[4], one past its 4 cells (step 252). That is the WRITE past user_args under the caller's sizing: the CVE's heap overflow, here over two arguments. | **p2 HOLDS; p1 FALSE as written** (V2 shows the write) |

## What it means for row 548
- **(A) is open: D6 needs no T change.** The next steps are the safety triple for p2 over D6's term, then the value (joined
  unescapes), then the reds by TLRefute's route. Each gets predictions first, at P2, priced in SURVEY-SUDO-D6.
- **The witness lesson** (for the reds' pins): a two-argument p1 witness must hold bytes AFTER its last argument, as sudo's memory
  does. Otherwise the first fault is the read past from, and the write past user_args is not reached.
