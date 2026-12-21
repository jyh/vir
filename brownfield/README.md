# brownfield/: C functions from open-source projects, through the VIR compiler to x86-64

This folder is a separate Lean project beside the VIR campaign. It takes C functions from public projects at pinned commits,
and asks which theorems about them the VIR and its compiler can carry down to x86-64 machine code. It began on 2026-11-28 as a
spike and grew into a layer.

## What goes in, and what is trusted
1. **The C source**, at a commit or tag named in each `object-*/CMD.txt`, with its licence beside it or in the file: zlib (`adler32_z`,
   `crc32_z`), OpenBSD `strlcpy`, musl `__dn_expand`, c-ares `ares_create_query`, and the unescape loop of sudo's
   CVE-2021-3156.
2. **clang -O0** turns it into LLVM IR (the exact command is in CMD.txt). The results take this IR as the meaning of the C.
3. **T** (`tools/llvm2s1.py`) translates the IR into the VIR's S1 language. T is this layer's own tool. It is tested (a
   self-test, a reference interpreter, differential runs against the native binary), and no theorem covers it. Every result trusts it.
4. **The compiler** (`../compiler`, `../s3`) lowers S1 to x86-64 in the x86lean model, at the sha that `../bridge/lakefile.toml`
   pins. Its correctness theorem is `compile_x86`: `../s3/S3/Cross3.lean`, and for this layer's programs a copy that a script makes of
   it over the layer's own chain, [`Brownfield/S3T/Cross3.lean`](Brownfield/S3T/Cross3.lean).
5. **Lean's kernel** checks every theorem, and each result page lists the axioms its theorems use. `tools/axioms_census.py` reads them
   from the build logs for every theorem in the three lists below: each uses propext, Classical.choice and Quot.sound at most.

## The theorems, and where to start
Three lists name the x86 theorems, each with its file and line:
- `HEADLINES-BROWNFIELD-X86.tsv`: what each compiled program computes, for the plain translation.
- `HEADLINES-BROWNFIELD-X86-HARDENED.tsv`: the same where a read of a cell that may not hold a byte stops the program.
- `HEADLINES-BROWNFIELD-STEPS.tsv`: how many x86 steps a compiled call takes, at most, with the bound.

Four to read first: [`unesc_x86j`](Brownfield/S2B/X86Uj.lean) (sudo's fixed unescape loop),
[`cares_versions_x86j`](Brownfield/S2B/Item5X86Ej.lean) (c-ares, the versions around CVE-2016-5180),
[`adler32_x86_steps`](Brownfield/S2B/X86AvSteps.lean) and [`strlcpy_x86_steps_z`](Brownfield/S2B/X86SvStepsZ.lean)
(how soon the compiled call returns).

Then the pages:
- `HARDENED-SUMMARY.md`: each hardened program through x86, and what the hardening costs its theorem (one premise).
- `CARES-WHOLE-SUMMARY.md`: the whole of c-ares `ares_create_query` 1.12.0 against its specification.
- `AGENT-FIX-SUMMARY.md`: a fix written by an agent and chosen by measurement, carried through the same chain as the
  shipped fix, down to [`cares_count_a1_x86j_value`](Brownfield/S2B/X86KA1j.lean).
- `RESULTS-STEPS-*.md`: the step bounds. Where a page's name ends in `-Z`, the bound is in the length of the string that is there, not in
  the length of its buffer. sudo's loop has only the bound in the buffer's length; `WHYNOT-STEPS-UNESC-Z.md` says why.
- Every claim has its premises in the theorem. A page's one-line summary says which earlier theorem's premises it takes.

## How the record is kept
- A `PREDICTIONS-*.md` page is committed before the first build of what it predicts. The `RESULTS-*.md` page of the same name
  scores it, false predictions included. The commit order is the evidence, which is why the history is kept and not squashed.
- `logs/bf-N.log` is build N. A build is judged by its `saltbuild EXIT=` line only. Red controls and failed attempts are kept too, so
  some logs show errors and unfinished proofs (`sorryAx`).
- `PRICE-*.md` pages are estimates written before the work; `SURVEY-*.md` pages are readings, not results.
- Pages cite commits by sha. The history was rewritten once for publication, and `../BROWNFIELD-SHA-MAP.tsv` maps each old sha to its
  public one. The rewrite changed wording only: paths into a private notebook, the names of two machines, and four commit messages
  that a later review had corrected.
- Pages cite rows of the campaign's private queue by number. The queue is not published. Nothing else of the layer is held back.

## Limits
- Only clang -O0 output is read. At -O1, clang removes the planted overflow of the first object, so -O1 IR says less.
- The IR was made by Apple clang 21.0.0 (clang-2100.4.1.1). On 2026-12-21 clang-2100.5.3.3 gave the same IR for 119 of the 121 -O0 files,
  the version stamps apart (`tools/ir_again.py`); the other two have no C file beside them.
- The step bounds are for the x86 model's steps, one per instruction. They are not times.
- The defects studied are public CVEs, 2014 to 2023.
