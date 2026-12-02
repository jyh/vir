# RESULTS — STATUS-vir row 583 step 1b: crc32_x86 and strlcpy_x86 re-derived from G (PREDICTIONS-X86-GEN-2)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin is 857a23f. X86GenCS.lean (tools/mk_x86_of_gen.py) was
committed at 4b6f39c, before its first build.

**All four x86 statements are now G's instances with one change, the value.** `crc32_x86_of_gen` and `strlcpy_x86_of_gen` are
GREEN at the first build (bf-299: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; X86GenCS 1.1 s), each on [propext,
Classical.choice, Quot.sound]. With unesc_x86_of_gen (RESULTS-X86-GEN) and adler_x86 (RESULTS-ADLER-X86, written from G), every
program over the x86 edge has its statement proved from G by ONE application and ONE value rewrite.

| id | verdict | receipt |
|---|---|---|
| GC1 | **HOLDS** | The tool re-extracted both statements from its own output at the write and found them byte-identical to their sources after the rename: crc32_x86 2,109 characters, strlcpy_x86 2,084. A mirrored copy with one planted change (`hcrc` → `hcrc'`) refused, rc 1, and wrote nothing. |
| GC2 | **HOLDS** | Each proof is `intro`, the Placed-derived bounds (crc32: hB; strlcpy: hLsB, hLdB, hdsB), ONE application of G, ONE `rw` by the value lemma's first conjunct, and `exact`. G's premises are the program's own stage lemmas and `loader_ok`. No s2_init, lift3u or word_no_fault appears: those are inside G. |
| GC3 | **HOLDS** | 1 build (bf-299, `ticket P2`, ≤ 2); X86GenCS 1.1 s (< 60 s). `git diff --name-only --diff-filter=MDR 857a23f..HEAD` lists 0 files. |

## Next (row 583 step 2)
The MetaM `#stmt_id` tool against G (SURVEY-STMT-ID; R1–R3 red first). Its one allowance is the program's value at VRel's
argument, in place of G's bound `w`. It scores C3 (crc32), SX3 (strlcpy), UX3 (D6) and adler's AX2 by machine.
