# PREDICTIONS — the bottom edge as a TEST ORACLE, sudo set_cmnd's W twin (STATUS-vir row 871; PRICE-ORACLE-X86-2 arm W)

Pinned 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`, BEFORE any binary of this arm is built. The tool is
tools/sudo_w_oracle_x86.py, with a NEW batch driver object-SUDO/w_native_batch.c (row 818's w_native.c unchanged beside it); both
committed with this file. Its `--counts` mode (no build) printed P1. It runs ONCE, `python3 -I tools/sudo_w_oracle_x86.py OUTDIR`
from brownfield/, its output kept as logs/oracle-sudo-w-x86.out. No Lean.

**The claim tested:** on each census case, clang's x86-64 code for the FIXED W twin (object-SUDO/unescape_fixed_w.c), as Rosetta
executes it, returns a non-NULL buffer holding `(joinW …).dropLast ++ [0]`, as `unesc_w_x86j_value` and `unesc_w_x86j_out` prove
our compiled code does. ⚖️ The helm's condition (@130,049,419) rides it: our theorems' caller holds TAGS under `--in-tag`; the
native caller here passes real pointers; the bytes compared do not depend on how the arguments are named.

| id | prediction |
|---|---|
| P1 | `--counts` (at this pin): TIE 1 · 1 · 1; "49686 cases (91 strings each side x 6 tag lists); in the domain 49686"; the controls must disagree on exactly "NOUNESC 4806 · NOSEP 33124" (second axis, by hand: NOSEP = 4 tag lists of 2+ arguments × 91² = 33,124; NOUNESC = 6 strings that `unesc` changes, so 546 + 546 + 546 + 3 × (91² − 85²) = 4,806). The run prints the same lines first. |
| P2 | All three batch builds compile; `file` arm64 for N, x86_64 for A and B. |
| P3 | Each batch run exits 0, no ASan report, 49,686 rows. |
| P4 | N, A, B: OW1 **49,686 of 49,686** each (`STR` and every byte through the NUL). |
| P5 | OW2 at each build: NOUNESC exactly its 4,806, NOSEP exactly its 33,124. |
| P6 | OW3 at each build: p1 on `a\` reads `ASAN:heap-buffer-overflow READ at 3 of a 3-byte region`; p2 on it `STR 61,5c,00` (row 818's pair, object-SUDO/w.native.txt). |
| P7 | VERDICT HOLDS, exit 0, at the ONE run. |

**What a HOLD would not claim:** Rosetta is a translator, not an x86-64 processor; strings of at most 2 bytes over ALPHA's 9
bytes and at most 3 arguments, not every input; the heap's cells past the list (the malloc's own) are not compared; the theorems
are partial; the TIE is textual.
