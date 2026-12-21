# brownfield/: C functions from open-source projects, through the VIR compiler to x86-64

This folder is a separate Lean project beside the VIR campaign. It takes C functions from public projects at pinned commits,
and asks which theorems about them the VIR and its compiler can carry down to x86-64 machine code. It began on 2026-11-28 as a
spike and grew into a layer.

## What goes in, and what is trusted
1. **The C source**, extracted from a commit or tag that each `object-*/CMD.txt` names, with the changes that the folder's `extract*.py` names,
   and with its licence beside it or in the file: zlib (`adler32_z`, `crc32_z`), OpenBSD `strlcpy`, musl `__dn_expand`, c-ares
   `ares_create_query` (its count, its writer and its size, and a whole-function twin), and the unescape loop of sudo's CVE-2021-3156,
   rewritten to walk its strings packed in one buffer. `object/` holds the project's own `sum_copy`, with two planted bugs.
2. **clang -O0** turns it into LLVM IR (the command is in CMD.txt). The results take this IR as the meaning of the C.
3. **T** (`tools/llvm2s1.py`) translates the IR into the VIR's S1 language. T is this layer's own tool. It is tested (a
   self-test, a reference interpreter, differential runs against the native binary), and no theorem covers it. Every result trusts it.
4. **The compiler** (`../compiler`, `../s3`) lowers S1 to x86-64 in the x86lean model, at the sha in this folder's `lake-manifest.json` (6f85116).
   The programs here are compiled WITHOUT index checks (`lower3u`), because each is shown not to fault. The compiler's theorem for that is
   `compile_x86_proved`: `../s3/S3/Proved.lean`, and for this layer a generated copy, [`Brownfield/S3T/Proved.lean`](Brownfield/S3T/Proved.lean).
5. **Lean's kernel** checks every theorem. For the theorems in the three lists below, `tools/axioms_census.py` reads the axioms from the
   build logs: propext, Classical.choice and Quot.sound at most. With `-v` it names the log for each.

## The theorems, and where to start
Three lists name 90 of the x86 theorems, each with its file and line:
- `HEADLINES-BROWNFIELD-X86.tsv`: the plain translations, three theorems of the compiler, and two small probes (`u32_add`, `land`).
- `HEADLINES-BROWNFIELD-X86-HARDENED.tsv`: the same programs where a read of a cell that may not hold a byte stops the program.
- `HEADLINES-BROWNFIELD-STEPS.tsv`: how many x86 steps a compiled call takes, at most, with the bound.

Four to read first:
- [`unesc_x86j_reaches`](Brownfield/S2B/TotalUj.lean): sudo's fixed unescape loop, compiled, reaches a state that holds the value it returns. The lists have an older form,
  [`unesc_x86j`](Brownfield/S2B/X86Uj.lean), which assumes a finished run of the source and lets the program stop out of room.
- [`cares_versions_x86j`](Brownfield/S2B/Item5X86Ej.lean): two versions of the c-ares writer return the same on every name that does NOT trigger CVE-2016-5180.
- [`adler32_x86_steps`](Brownfield/S2B/X86AvSteps.lean) and [`strlcpy_x86_steps_z`](Brownfield/S2B/X86SvStepsZ.lean): how soon the compiled call returns.

Theorems named `…_reaches` assume no run and leave no other way to stop (`RESULTS-TOTAL-OF.md`). Theorems named `…_fn` are about ONE program for all values of
the scalar arguments (`RESULTS-PARAMS.md`). Most of both kinds are in no list.

Then the pages:
- `HARDENED-SUMMARY.md`: the hardened programs of its rows, and the premise each theorem gained (one, or none for `sum_copy`).
- `CARES-WHOLE-SUMMARY.md`: the whole of c-ares `ares_create_query` 1.12.0 against its specification.
- `AGENT-FIX-SUMMARY.md`: a fix written by an agent and chosen by measurement, carried through the same chain as the
  shipped fix, down to [`cares_count_a1_x86j_value`](Brownfield/S2B/X86KA1j.lean).
- `RESULTS-STEPS-*.md`: the step bounds. Where a page's name ends in `-Z`, the bound is in the length of the string that is there, not in
  the length of its buffer. sudo's loop has only the bound in the buffer's length; `WHYNOT-STEPS-UNESC-Z.md` says why.
- `s4/RESULTS-S4-*.md`: the machine code itself, run: crc32_z against zlib, and sudo's loop, old and fixed, on the inputs of the CVE.

For the premises, read the theorem and not a page's summary of it.

## Checking it
- `lake build Brownfield.S2B.X86Uj` in this folder builds one theorem's file; `lean-toolchain` and `lake-manifest.json` pin the rest. The record's builds ran the
  same through `logged-build.sh`, whose queue wrapper, `saltbuild.sh`, is not in the repository. No fresh clone was built for this page.
- `python3 -I tools/axioms_census.py -v` reads the logs, and needs no Lean. `python3 -I tools/ir_again.py OUTDIR` compiles the C to IR again (macOS).

## How the record is kept
- A `PREDICTIONS-*.md` page is committed before the first build of what it predicts. A `RESULTS-*.md` page, usually of the same name,
  scores it, false predictions included. The commit order is the evidence, which is why the history is kept and not squashed.
- `logs/bf-N.log` is build N. Its `saltbuild EXIT=` line says whether it built, and its axiom lines what a theorem rests on. Red controls and failed
  attempts are kept too: about half of the logs end red, and some print `sorryAx`, an unfinished proof.
- `PRICE-*.md` pages are estimates written before the work; `SURVEY-*.md` pages are readings, not results.
- Pages cite commits by the first digits of a sha. The history was rewritten once for publication, and `../BROWNFIELD-SHA-MAP.tsv` maps each old
  sha to its public one. The rewrite changed wording only: paths into a private notebook and a home folder, the names of two machines, and four
  commit messages that a later review had corrected.
- **Cited and not published:** the campaign's queue (cited by row number), the notebook's briefs and reviews (the spike's predictions among them), and the
  branch `router-concrete`, which holds the Lean file and logs behind `RESULTS-ROUTER-R1.md` to `-R3.md`.
- Pages written before 2026-12-21 may say that nothing is pushed or that the branch is not public. That was so when they were written.
- Words: a *head* is one working session, and a *row* one item of the queue. The *helm* coordinates the campaign; *kent* and other names are reviewing sessions; *the
  Captain* is the project's owner. S1, S2 and S3 are the compiler's stages (`../SUMMARY-compiler.md`); codes such as O111 or D6 are labels.

## Limits
- **One byte of a C buffer takes 8 bytes of the model's memory.** The compiled code cannot be called on an ordinary byte string.
- **Scalar arguments are constants of the compiled program**, one program for each value, except in the `…_fn` theorems.
- **The calling convention is the compiler's own** (`DriverCall`, `../s3/S3/Place3.lean`), not the system's. One program, crc32_z, has a wrapper for the system's (`s4/RESULTS-S4-WRAP.md`).
- **A theorem named `…_value`, `…_steps` or plainly `…_reaches` speaks of the returned value and not of the memory.** Those named `…_out_…` give the cells too.
- The step bounds count the x86 model's instructions. They are not times.
- Only clang -O0 output is read. At -O1 clang removes the first object's local buffer, and with it the planted write past its end; the planted read past the source stays.
- The IR was made by Apple clang 21.0.0 (clang-2100.4.1.1). On 2026-12-21 clang-2100.5.3.3 gave the same IR for 119 of the 121 -O0 files,
  the version stamps apart; the other two have no C file beside them.
- The theorems concern public CVEs of 2014, 2016 and 2021. Four more, of 2015 to 2023, were surveyed or tested, with no x86 theorem.
