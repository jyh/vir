# brownfield/: C functions from open-source projects, through the VIR compiler to x86-64

This folder is a separate Lean project beside the VIR campaign. It takes C functions from public projects at pinned commits,
and asks which theorems about them the VIR and its compiler can carry down to x86-64 machine code. It began on 2026-11-28 as a
spike and grew into a layer.

## What goes in, and what is trusted
1. **The C source**, extracted from a commit or tag that each `object-*/CMD.txt` names, with the changes that the folder's `extract*.py` or the file's own
   header names, and with its licence beside it or in the file (musl's in `object-MUSL/` and, for the copies of 1.1.7, in `object-NEXT887/upstream/`, where those of c-ares 1.19.0, cJSON 1.7.10 and mbedtls 2.7.0 are too; the copies of the next version of each, musl 1.1.2 and 1.1.8, c-ares 1.19.1, cJSON 1.7.11 and mbedtls 2.7.2, have no second notice, because each of those versions' notices is byte-equal to the one here, compared on 2026-12-22 with the projects' release archives and tags): zlib (`adler32_z`, `crc32_z`), OpenBSD `strlcpy`, musl `__dn_expand`, c-ares
   `ares_create_query` (its count, its writer and its size, and a whole-function twin), and the unescape loop of sudo's CVE-2021-3156,
   rewritten to walk its strings packed in one buffer. `object/` holds the project's own `sum_copy`, and two copies of it with one planted bug each.
2. **clang -O0** turns it into LLVM IR (the command is in CMD.txt). The results take this IR as the meaning of the C.
3. **T** (`tools/llvm2s1.py`) translates the IR into the VIR's S1 language. T is this layer's own tool. It is tested (a
   self-test, a reference interpreter, differential runs against the native binary), and no theorem covers it. Every result trusts it.
4. **The compiler** (`../compiler`, `../s3`) lowers S1 to x86-64 in the x86lean model, at the sha in this folder's `lake-manifest.json` (6f85116).
   The programs here are compiled WITHOUT index checks (`lower3u`): each theorem shows that its program does not fault on the inputs that the theorem
   admits. For a vulnerable version those are most often only the inputs that do not trigger its bug. On the others the theorems about a program without checks cover three cases: the name writer of c-ares 1.11.0 (CVE-2016-5180), cut out of its function, for every name below 2^20 bytes and every buffer of 1 to 2^20 cells, with the name in front of the buffer: it returns as if all were well, and the bytes that do not fit stand in the caller's cells behind it (`wv_overflow_pair`, `RESULTS-CARES-SHORT.md`), and in a buffer of the library's own count, for every name that the writer accepts and that ends on an escaped dot, that is ONE cell, written with a 0 (`wv_own_size`, `RESULTS-CARES-OWN.md`), and for every other name below 2^20 bytes it is none of the cells behind the buffer that the theorem names, up to 2^20 of them (`wv_own_off`, the same page); sudo's old loop where the bug is hit and the text still fits its buffer (`p1_x86_any_out_reaches`, `RESULTS-SUDO-P1-EXACT-UP.md`, and its hardened twin, `RESULTS-SUDO-P1-EXACT-J.md`), and, for every input of at most 2^20 bytes for which one pass has a text, where the text does NOT fit a `user_args` of one cell at least: all of it is written, the rest in the caller's cells behind the buffer (`p1u_ran`, `p1_overflow_pair`, `RESULTS-SUDO-SHORT.md`), and closed calls, two of that loop and one of the name writer of c-ares 1.11.0, where the overflow itself is what the theorem says: two bytes behind the buffer (`cve_2021_3156_pair`, `RESULTS-SUDO-HARM.md`, and on a second call, on which sudo's own loop header writes the same bytes in a test, `cve_2021_3156_pair_last`), and a 0 on the first byte of the name behind it (`cve_2016_5180_pair`, `RESULTS-CARES-HARM.md`; that writer is cut out of its function and has a buffer of its own, and the byte that the library's function writes behind its allocation is another one). Two vulnerable loops, sudo's and the name writer of c-ares 1.11.0 (CVE-2016-5180), were compiled WITH the checks too, and there the theorems speak of the inputs with the bug as well: `p1c_ran_full` (below) and `wvc_ran_full` (`RESULTS-CARES-BUFFER.md`), and for the name right behind the buffer, where the overflow of that writer reaches it, `wvc_ran_behind` (`RESULTS-CARES-BEHIND.md`). The compiler's theorem for that is
   `compile_x86_proved`: `../s3/S3/Proved.lean`, and for this layer a generated copy, [`Brownfield/S3T/Proved.lean`](Brownfield/S3T/Proved.lean).
5. **Lean's kernel** checks every theorem. For the theorems in the three lists below, `tools/axioms_census.py` reads the axioms from the
   build logs: propext, Classical.choice and Quot.sound at most. With `-v` it names the log for each.

## The theorems, and where to start
`STUDY-SUMMARY.md` has the layer on one page: what the theorems cost in builds against their prices, how the predictions did, and what the theorems on overflows say.

Three lists name x86 theorems, each with its file and line (`python3 -I tools/axioms_census.py` prints how many):
- `HEADLINES-BROWNFIELD-X86.tsv`: the plain translations, three theorems of the compiler, and two small probes (`u32_add`, `land`).
- `HEADLINES-BROWNFIELD-X86-HARDENED.tsv`: programs translated so that a read of a cell that may not hold a byte stops them. musl, the whole
  of c-ares and the agent-written fixes have their value theorems only here; the list of steps has bounds for two of these programs (`dn_x86j_steps` for musl,
  `cares_count_a1_x86j_steps` and its `_z` for an agent-written fix).
- `HEADLINES-BROWNFIELD-STEPS.tsv`: how many x86 steps a compiled call takes, at most, with the bound.

Six to read first:
- [`p2j_ran_args`](Brownfield/S2B/RanArgs.lean): sudo's fixed unescape loop, compiled, at fixed addresses and in terms of registers and 64-bit words alone: for any arguments, packed as sudo's caller sizes them, the machine returns with the
  arguments unescaped and joined in its buffer (`RESULTS-S4-SUDO-RAN-FIXED.md`; axioms: `logs/bf-1433.log`). [`p2j_ran_args_steps`](Brownfield/S2B/RanUjSteps.lean) says in how many steps, at most.
- [`p1c_ran_full`](Brownfield/S2B/RanUcFull.lean): the old loop, that of CVE-2021-3156, compiled with bounds checks, on every input of 1 to 2^20 cells: it returns, or it stops with the status FAULT; the cells in front of its buffer and behind it are as they were, and
  what the buffer holds is said at both ends. The checks stop the overflow and do not mend the bug (`RESULTS-SUDO-P1-CHECKED.md`, `RESULTS-SUDO-BUFFER.md`; axioms: `logs/bf-1474.log`).
- [`unesc_x86j_out_reaches`](Brownfield/S2B/TotalUj.lean): sudo's fixed unescape loop, compiled, reaches a state that holds the value it returns and the cells of its
  output buffer (axioms: `logs/bf-1275.log`). The lists have an older form, [`unesc_x86j`](Brownfield/S2B/X86Uj.lean), which gives the value only, assumes a finished run
  of the source, and lets the program stop out of room.
- [`cares_versions_x86j`](Brownfield/S2B/Item5X86Ej.lean): of the older form too. Every run that finishes, and does not stop out of room, returns the same
  value in two versions of the c-ares writer, each in the room its own version sizes, for names that do NOT trigger CVE-2016-5180, whose cells hold bytes, whose
  length is below 2^63, and for which the size that 1.11.0 counts (`cntK`; for a name that is not empty and has no escape and no final dot, its length and 2) and every label that the
  writer's scan reaches are below 2^31. So it says nothing of such a plain name of 2^31 - 2 bytes or more.
- [`adler32_x86_steps`](Brownfield/S2B/X86AvSteps.lean) and [`strlcpy_x86_steps_z`](Brownfield/S2B/X86SvStepsZ.lean): how soon the compiled call returns.

Theorems named `…_reaches` assume no run and, given room for two small numbers, leave no other way to stop (`RESULTS-TOTAL-OF.md`). Theorems named `…_fn` are about ONE program for all values of
the scalar arguments (`RESULTS-PARAMS.md`). No theorem of either name is in a list; the list of steps has `crc32_x86_fn_steps`, which is `crc32_x86_fn`'s statement with the number of steps in it.

Then the pages:
- `HARDENED-SUMMARY.md`: the hardened programs of its rows, and the premise each theorem gained (one, or none for `sum_copy`).
- `CARES-WHOLE-SUMMARY.md`: the whole of c-ares `ares_create_query` 1.12.0 against its specification; and, copied from
  six result pages, the count and the name writer of c-ares 1.11.0 on one machine: each page's own sentence with its
  premises, and its own list of what it does not say.
- `AGENT-FIX-SUMMARY.md`: a fix written by an agent and chosen by measurement, carried through the same chain as the
  shipped fix, down to [`cares_count_a1_x86j_value`](Brownfield/S2B/X86KA1j.lean).
- `RESULTS-STEPS-*.md`: the step bounds. Where a page's name ends in `-Z`, the bound is in the length of the string that is there, not in
  the length of its buffer. sudo's loop has two: `RESULTS-STEPS-UNESC.md` in the buffer's length, and `RESULTS-STEPS-Z-PACKED.md` in the bytes that its
  arguments occupy, by a checker that counts NULs (`WHYNOT-STEPS-UNESC-Z.md` says why the one before it could not).
- `s4/RESULTS-S4-*.md`: the machine code itself, run under Rosetta 2 and NOT on an x86-64 processor: crc32_z against zlib in 693 runs (362 different buffers, 684 different pairs of a starting value and a buffer), and sudo's loop, old and fixed,
  on 1,003 made inputs, 371 of them with the bug. `RESULTS-S4-SUDO-STEPS.md`: the instructions of the fixed loop counted,
  against the bound proved in [`unesc_x86j_steps_z`](Brownfield/S2B/X86UjStepsZT.lean).

For the premises, read the theorem and not a page's summary of it.

## Checking it
- `lake build Brownfield.S2B.TotalUj` in this folder builds that file and all it imports (mathlib first); `lean-toolchain` and `lake-manifest.json` pin the rest. The record's builds ran the
  same through `logged-build.sh`, whose queue wrapper, `saltbuild.sh`, is not in the repository. On 2026-12-26 a hosted runner of GitHub, with
  nothing of ours on it before, built that file and 683 others of this folder's 997 library files, with mathlib taken compiled from its cache: `STUDY-SUMMARY.md`,
  section 4, row 6.
- `Audit.lean` and `Audit2.lean` print the axioms of the listed theorems, and of two that are in no list (`unesc_x86j_reaches` and `unesc_x86j_out_reaches` of
  `Brownfield/S2B/TotalUj.lean`, which `tools/mk_audit.py` names itself: 95 as the files stand, 93 of them listed), in one build each. `logs/bf-1362.log` and `logs/bf-1363.log` are those builds, of the two files as the first part
  of the history left them. The second part listed two more theorems, `compile_x86_mem_steps` and `p2_x86j_any_out_steps`, and changed both files: the axiom lines
  of the two are in `logs/bf-1461.log`, printed by `Brownfield/S2B/MemSteps.lean` and `Brownfield/S2B/X86UjAnySteps.lean`, and no log in this folder
  is a build of `Audit.lean` or of `Audit2.lean` as they stand now. They are two files because two modules declare one name.
- `python3 -I tools/axioms_census.py -v` reads the logs, and needs no Lean. `python3 -I tools/ir_again.py OUTDIR` compiles the C to IR again (macOS).

## How the record is kept
- A `PREDICTIONS-*.md` page is committed before the first build of what it predicts. A `RESULTS-*.md` page, usually of the same name,
  scores it, false predictions included. The commit order is the evidence, which is why the history is kept and not squashed.
- `logs/bf-N.log` is build N. Its `saltbuild EXIT=` line says whether it built, and its axiom lines what a theorem rests on. Red controls and failed
  attempts are kept too: about half of the logs end red, and some print `sorryAx`, an unfinished proof.
- `PRICE-*.md` pages are estimates written before the work; `SURVEY-*.md` and `CENSUS-*.md` pages are readings, not results; `DESIGN-*.md` and `PLAN-*.md` pages are
  proposals. `probes/` holds measurements, `attempts/` controls and failed tries, `packets/` the fixes as diffs.
- Pages cite commits by the first digits of a sha. The history was rewritten for publication, in two parts, and `../BROWNFIELD-SHA-MAP.tsv` maps each old
  sha to its public one. The rewrite changed wording only: paths into a private notebook and a home folder, the names of two machines, names of files of that notebook and titles of its notes (briefs, reviews, scripts and notes, which became descriptions), and sixteen
  commit messages: four that a later review had corrected, which say so, and twelve in which a name or a title was replaced. 179 files of the first part's tip differ in 269 lines; 16 of them are not pages (the lake file, three logs, twelve scripts).
  **Not every pointer into the notebook was replaced.** In 51 code files under `tools/`, `Brownfield/` and `attempts/` the names were left, so that those files stay byte for byte what the recorded builds and audits used: 13 names of the notebook's notes, in 57 comment lines. For the same reason 9 names of its scripts stand in 9 files under `probes/` and `tools/`. One of its files is cited by the name EXEC-CLAIMS in 18 lines of 9 files under `probes/steps2/`; that name was left as an id, and the rewrite changed two of those files in other lines. Four more names stand in `tools/llvm2s1.py`, `PRICE-T-TRUST.md`, `PREDICTIONS-CUT-PLANNER.md` and an older version of `tools/cut_planner.py`: the tree holds a hash of each of them (`PRICE-T-TRUST.md` cites the blob of an earlier version of itself), which a change would have made false. And 10 commit ids of the notebook's own repository are cited in 14 lines.
  Ids were left everywhere, in pages too: a row of the notebook's table is cited as `STATUS-vir row N` (3,329 lines of this layer at the first part's tip), a review as `READ-N` (19 ids, in 99 lines and 26 commit messages), a bank by its number (18 lines), and a note of the notebook as a card, by its topic (48 lines). The notebook is not published, so none of these leads anywhere; some lines repeat a title, a heading or a sentence that the notebook also holds. The counts are those of searches for the notebook's own file names, titles and id forms at the layer's tip, the titles by their words and by the stems of their words; a pointer in other words may remain.
  **The second part** (271 commits, whose rows follow the first part's in the map) was rewritten by the same rules, which change no commit of the first part, and by one more: in what the second part adds, a row of the notebook's table is written `row N` alone. The older rules changed 2 pages of the second part's tip. The new one changed 259 files of it in 287 lines: 132 Lean files, each in one line of its opening comment, 85 pages, 41 scripts and one C file; `SHA256-MAP-2.tsv` lists the Lean files by version, because logs print the hash of the old text. No commit message of the second part was changed. So a row is cited in two forms: files that the second part did not touch keep `STATUS-vir row N` (3,291 lines; the 22 files of the first part that the second part edits held 38 such lines and hold none now), and everything newer says `row N`. The other counts above are those of the first part's tip and were not all taken again: a search of the second part's commits for the notebook's file names found none, and reviews are now cited as `READ-N` by 21 ids in 105 lines.
- **Cited and not published:** the campaign's queue (cited by row number), the notebook's briefs and reviews (the spike's predictions among them), and the
  branch `router-concrete`, which holds the Lean file and logs behind `RESULTS-ROUTER-R1.md` to `-R3.md`.
- Pages written before 2026-12-21 may say that nothing is pushed or that the branch is not public. That was so when they were written.
- Words: a *head* is one working session, and a *row* one item of the queue. The *helm* coordinates the campaign; *kent*, *evidence*, *mojave*, *paris* and other names are other working sessions, some of which review; *the
  Captain* is the project's owner. S1, S2 and S3 are the compiler's stages (`../SUMMARY-compiler.md`); codes such as O111 or D6 are labels. *box-1* and *box-2* stand for the two machines that the builds ran on.

## Limits
- **One byte of a C buffer takes 8 bytes of the model's memory.** The compiled code cannot be called on an ordinary byte string, except crc32_z
  through its wrapper, which copies the bytes into cells.
- **Scalar arguments are constants of the compiled program**, one program for each value, except in the `…_fn` theorems.
- **The calling convention is the compiler's own** (`DriverCall`, `../s3/S3/Place3.lean`), not the system's. One program, crc32_z, has a wrapper for the system's (`s4/RESULTS-S4-WRAP.md`).
- **A theorem speaks of the returned value only, unless its name has `_out`.** Those give the cells of the buffers it names too.
- The step bounds count the x86 model's instructions. They are not times.
- Only clang -O0 output is read. At -O1 clang removes the first object's local buffer, and with it the planted write past its end; the planted read past the source stays.
- The IR was made by Apple clang 21.0.0 (clang-2100.4.1.1). On 2026-12-21 clang-2100.5.3.3 gave the same IR for 119 of the 121 -O0 files,
  the version stamps apart; the other two have no C file beside them.
- The CVEs that the theorems concern are of 2014, 2016 and 2021. Five more, of 2015 to 2023, in four functions, were surveyed or tested, with no x86 theorem.
- **A search for `sorry` finds it, and not in a file that holds a listed theorem.** On 2026-12-24 the word stands in 298 lines of 49 of the 1,613 Lean files
  here (`git grep -n -w sorry -- '*.lean'` in this folder): 280 under `attempts/`, the failed tries and the planted faults that are kept on purpose; 13 places left open
  in one probe, `Brownfield/DnS3Probe.lean`, whose header says that nothing in it is proved; 3 comments; and the 2 planted controls of `Audit.lean` and `Audit2.lean`,
  which are there so that the audit is seen to print `sorryAx` for a theorem that has it. None of the 83 files that the three lists name has the word, and for the
  listed theorems `tools/axioms_census.py` reads the axioms from the build logs: none of them rests on `sorryAx`.
