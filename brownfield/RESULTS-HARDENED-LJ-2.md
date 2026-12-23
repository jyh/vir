# RESULTS — STATUS-vir row 746, strlcpy's stage 4a: the HARDENED term at x86 (pinned 62ae342)

Scored by the 178th vir head on local branch `brownfield-layer`. The order: the pin with its tool (62ae342); the objects, bf-618's
log, ADDENDUM 1 and the red (04b0688, amended once before any push to correct ADDENDUM 1's typed clock time to the tool's 16:42);
bf-619 (the red).

**OpenBSD's strlcpy, translated with unwritten reads FAULTING, compiles to x86 with its value.** `S2BX.strlcpy_x86j` is the plain
`strlcpy_x86` plus ONE premise, `hbyte` (every cell of src's region a byte), over the hardened typed instance: every terminating
source run is matched, at some x86 step count, by an x86 state R3-related to a word run that ends `done` with src's string length,
or by a resource exit. `svj_noFaultP` carries S3's NoFaultP from the hardened safety triple; `strlcpy_cvj_compiled` the word run.

| id | measured | verdict |
|---|---|---|
| HL15 | InstSvj and X86Svj `cmp`-equal to the dry run (before any build). | **HOLDS** |
| HL16 | bf-618: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, the first build of both; by tokens (scratch stmt_diff.py) each statement = the plain + the `hbyte` binder + the hardened instance's names only (`strlcpy_cvj_compiled`: `eTyS` → `eTySj` ×4, `Γs` → `Γsj` ×3, `svTr` → `svjTr`; `svj_noFaultP`: `eTyS` → `eTySj`; `strlcpy_x86j`: `eTyS` → `eTySj` ×12, `Γs` → `Γsj` ×11, `svTr` → `svjTr`); all three on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HL17 | bf-619 (audit): `saltbuild EXIT=1`, **ONE error, at :73:120** (`Application type mismatch`), as ADDENDUM 1 placed it; `strlcpy_x86j` then reads `sorryAx`. | **HOLDS** |
| HL18 | 2 logs (bf-618, bf-619) against the bound 3. From the toplevel, `git diff --name-only --diff-filter=MDR 62ae342^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 4). | **HOLDS** |

**4 of 4 HOLD.**

## What it says, and what it does not
- strlcpy is hardened through x86 in 8 logs (bf-612..619), every object green at its first build: stage 0 (2), stages 1–3 (4, one
  of them the pre-pin measurement), stage 4a (2).
- `strlcpy_x86j` has no closed application yet, so the hardened list would read it UNGROUNDED: the witness, its walk and main side
  are row 746's last step. Not planned: a twin of `strlcpy_x86_of_gen` (the hardened list carries no `_of_gen` row).
