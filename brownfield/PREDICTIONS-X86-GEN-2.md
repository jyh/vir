# PREDICTIONS — STATUS-vir row 583 step 1b: crc32_x86 and strlcpy_x86 re-derived from G

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`, BEFORE X86GenCS.lean exists in the tree and before
any build for it. Row 583 step 1 (RESULTS-X86-GEN) built G (`S3.B.G.compile_x86_noovf`) and re-derived unesc_x86 from it as
unesc_x86_of_gen. Row 588 (RESULTS-ADLER-X86) wrote adler_x86 from G directly. This step does the same for the two earlier
programs, the optional step row 583 names before the MetaM `#stmt_id` tool (step 2). After it, all four x86 statements are G's
instances with one change each, the value. That is what the tool will score.

## The object
- **`tools/mk_x86_of_gen.py`** (committed with this pin) writes **`Brownfield/S2B/X86GenCS.lean`** (namespace `Brownfield.S2BX`,
  one `section` per program with that program's own `open`s):
  - each STATEMENT is copied byte for byte from its file (X86Cv.lean, X86Sv.lean), from `theorem <name> (` through `:= by`. Only
    the name changes, to `crc32_x86_of_gen` / `strlcpy_x86_of_gen`;
  - each PROOF is written in the tool. It is `intro`; the bounds the program's own Inst file derives from `Placed` (crc32: hB;
    strlcpy: hLsB, hLdB, hdsB); ONE application of G; ONE `rw` by the value lemma's first conjunct (cv_value_typed,
    sv_value_typed); and `exact`;
  - before writing, the tool re-extracts both statements from its output and compares them with the sources, byte for byte.
- **Measured before this pin** (the dry run, to scratch):
  - 102 lines;
  - both statements IDENTICAL to their sources: crc32_x86 is 2,109 characters, strlcpy_x86 2,084;
  - red first: a mirrored copy of the tool with ONE planted change in crc32's copied statement (`hcrc` → `hcrc'`) refuses ("crc32_x86's
    statement differs from its source", rc 1) and writes nothing.

## Predictions
| id | prediction |
|---|---|
| GC1 | Both statements are byte-identical to crc32_x86's and strlcpy_x86's after the one rename (the tool's check, re-run at the write). |
| GC2 | **`crc32_x86_of_gen` and `strlcpy_x86_of_gen` are GREEN on the three axioms.** Each proof uses G, the program's own stage lemmas (typed, wf, fnOk, ok2, hlen, good, hT, envRel_cap2, noFaultP, srcInRange_typed, value_typed) and `loader_ok`, and nothing else: no s2_init, no lift3u, no word_no_fault (G's). |
| GC3 | **Budget:** 1 build at P2 (≤ 2) on committed sources; the module builds in under 60 s. 0 edits to existing files: `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files. |

## What would show this file wrong
- a statement that differs from its source in any byte but the name;
- a proof needing a lemma beyond those named in GC2;
- an axiom beyond the three;
- this file edited after X86GenCS.lean exists.
