# RESULTS-BYTES-BOUND — STATUS-vir row 805, METHOD S′: the whole of c-ares's x86 code bytes BOUNDED structurally; four of its five x86 code facts closed at one instance

Scored 2026-12-06 by the 192nd vir head against PREDICTIONS-BYTES-BOUND as pinned (9ab3e7c). Two logs of record: bf-852 (green)
and bf-853 (red), after nine declared probes (bf-843 to bf-851). **All five predictions HOLD.**

## Verdict
- **GENERIC (Brownfield/S2B/BytesBound.lean, names no program): a whole program's code bytes are at most its prologue's plus a
  structural bound.** That bound, `gszB`, mirrors the lowering's structural size term for term. Each piece's bytes are
  replaced by 15 times its closed-form length, and an operand's fetch code has that length in closed form (`evalTo_length`).
  Deciding it builds no instruction list.
- **The whole (Brownfield/S2B/CodeWj.lean, at `eTyWj 1 1 4660 1 1280`, ilen15, base0):**
  - its code bytes are < 2 ^ 40 (`bytesWj_lt`), hence X1's and X2's `hbytes` (`hbytesWj`, < 2 ^ 64) and `hcanon` (`hcanonWj`);
  - its buffer needs are at most 31 (main) and 59 (the table body), which are `hNm` and `hNt` under a layout with `bufN ≥ 59`.
  - The kernel decides the bound in seconds: bf-851's probe read 7.26 s at a 2,449,408 KB peak physical footprint. The
    exact sizes by evaluation passed 64 GB (bf-847) and that route is withdrawn.
- Not here: `hstub`, which is a layout's, and the rest of a closed witness (the four-region store and layout with the
  allocation, the source run, the walk). The whole's x86 statements stay UNGROUNDED until those exist.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| P1 | bf-852, target `Brownfield.S2B.CodeWj`: `saltbuild EXIT=0`; `:L:C: error` 0, `^error: …:L:C:` 0, any `error` 0; `sorry` 0; 0 lines naming a timeout or the heartbeat maximum. Built: BytesBound (969 ms), CodeWj (13 s) | **HOLDS** |
| P2 | BytesBound: `gsz_le`, `dsz_le`, `bytes_allCode_le` on `[propext, Quot.sound]`. CodeWj: `boundWj_lt`, `needMainWj`, `needTblWj` on `[propext]`; `bytesWj_lt`, `hbytesWj` on `[propext, Quot.sound]`; `hcanonWj` on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| P3 | bf-853 `attempts/BytesBoundRed.lean`, after bf-852: `saltbuild EXIT=1`; `:L:C: error` 1, `^error: …:L:C:` 0, at **110:90**, "Application type mismatch: The argument rfl …" (gsz_le's `.ret` case against the mutated `15 * 1`) | **HOLDS** |
| P4 | `git diff --diff-filter=MDR --name-only 9ab3e7c^ 9ab3e7c`: brownfield/PRICE-CARES-WHOLE-X86-WITNESS-CODE.md only | **HOLDS** |
| P5 | 11 logs: bf-843–851 (probes) and bf-852, bf-853 (of record) | **HOLDS** |

## Limits
- **The guard covered nothing in bf-852.** tools/footprint_guard.sh as pinned matched only an AUDIT build's `lean -M`, so it
  read nothing for the module build: logs/footprint-bf-852.out reads MAX 0, a false zero. The build took 13 s.
  - It now matches the lean process by executable name, for either build form.
  - Its control (the same comm filter over shells) matched 73.
  - The fixed form has NOT yet watched a build.
- The facts hold at ONE instance (`eTyWj 1 1 4660 1 1280`). The bound's evaluation reads the program, so another instance is
  another `decide`, at the same cost.
- ilen15 counts every non-branch instruction as 15 bytes, so the bound is in x86lean's coarse length model, as every
  witness here is.

**LATER (2026-12-06, the 193rd head; desk ADZ):** the "UNGROUNDED / no closed witness" reading above is SUPERSEDED. At one instance the whole's two x86 statements are CLOSED (RESULTS-CARES-WHOLE-X86-WIT4-RUN), their main side holds with no resource exit (RESULTS-CARES-WHOLE-X86-MAIN), and the harness reads both GROUNDED (RESULTS-HEADLINE-WHOLE-GROUND).
