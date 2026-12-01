# STATUS-vir row 548, arm (A): the D6 intake — predictions, BEFORE any extraction, compile or T run

Written 2026-12-01 by the 121st vir head on local branch `brownfield-layer`, after SURVEY-SUDO-D6 (99567c4) and the two-arm post
(@118,723,418).
**When this file is committed:** object-SUDO/extract_d6.py exists, but it has not run. No D6 C file, IR or T output exists.

| id | prediction |
|---|---|
| DI1 | **extract_d6.py writes both files and changes ONE line of each loop** (the av header). `diff` against extract.py's unescape.c / unescape_fixed.c loop lines shows that line, the signature and the D3/D5 differences only. |
| DI2 | **Both compile** under object-SUDO/CMD.txt's O0 command, with no warning about the changed header. |
| DI3 | **T (a41be8e, unchanged) ACCEPTS both in `--layer --no-default --movechk`** with NO new rule. The moving slots are from.addr and to (as the narrowed files) plus k.addr as a promoted scalar. |
| DI4 | **In T's interpreter**, on two-argument witnesses: p2 returns user_args holding the two unescapes joined by one space, then a NUL; p1 on `\` NUL `x` NUL with k = 2 and the caller's sizing (size = 4) WRITES past user_args (a store or probe fault on user_args). Here the over-read enters the second argument INSIDE from's region, as in sudo. |

**What would show this file wrong:** a refusal by T (that refusal is then the next T row); a second changed line; p1 not faulting on
user_args under the caller's sizing.
