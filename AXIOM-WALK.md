# AXIOM-WALK: what was read of this repository's Lean, by hand, for axioms beyond the usual three
Written 2026-12-24, reworded 2026-12-26 after a non-author's read. Every number is of commit 1522799689b3 unless it says otherwise.

## The question
Would an `axiom`, a `sorry` or a `native_decide` in a declaration that nobody names pass this repository's checks? **Yes.** No hosted workflow that runs on every change runs Lean (`.github/workflows/fresh-build.yml`, added on 2026-12-26, is started by hand or by a push to its own branch, and reads the 107 theorems of `brownfield/STUDY-SUMMARY.md` only), and the audits that are run by hand ask only for the names that an audit file prints. So the compiled files were walked, by hand. No fault was known before, and none was found.

## What ran
- **The tool** is `scripts/axiom_walk.lean` of [jyh/saltworks](https://github.com/jyh/saltworks) at 57851252, byte for byte (sha256 begins 639e5cfc6404425e). It takes a list of files and prints one line of JSON: every constant stored in those files that rests on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- **Every run has two planted modules in its list:** a theorem proved by `sorry`; and a declared axiom with two theorems that use it and one that does not. A run counts only if the tool lists the `sorry` theorem, lists the axiom with exactly its two users, does not list the clean theorem, and lists nothing else. This shows in each run that the tool lists a direct fault. It does not show that it follows one through a large module.
- **The lists are the library folders, not what the default build compiles.** The commit has 2,225 `.lean` files in 17 Lake projects. 1,297 are library files, 1,298 entries in the lists, for one file of k7 is also in a library of brownfield; 296 of them are reached from a default target. The walk takes every entry that has a compiled file and whose own library imports all have one.

## What it read
| what | files walked | reads |
|---|---|---|
| 15 projects (bridge, compiler, compose, deflate, k5, k7, l1 to l5, lean, s3, virp, x86compose) | 300 of 300 | clean in all 15 |
| km alone | 1 of 1 | clean, and it says little: `KM.lean` holds nine imports and declares nothing |
| km with the libraries of the nine projects that it requires, at this tree's own versions | 179 of 180 | clean |
| brownfield, in 130 parts (each a module that no other walked library file imports, with all that it imports) | 968 of 997 | clean in all 130 |

**No constant stored by a walked library file rests on an axiom beyond the usual three.** 1,269 of the 1,298 entries were walked.

## What it did not read
- **29 library files of brownfield**, by name at the end:
  - 24 hold planted mistakes and are made not to compile;
  - one, `S2B/X86SvStepsZCtl.lean`, was meant to compile and does not: it is kept as the record of two predictions that the kernel refused;
  - one is a generated file of two definitions that was never built;
  - three are the closed example of `crc32_z` and two files that import it. The example has no compiled file, and to build it again passed 53 GB of memory. `X86WitCr` and `X86WitCrj` have the `#print axioms` lines of their logs of 2026-12-05 (`bf-577`, `bf-648`), which are older than a change to modules that they import. `X86WitGenj` has only `example`s and no reading of its axioms at all.
- **No `example`.** An `example` stores no constant, so the walk can not see one. The walked files of brownfield hold about 3,300. For these the only reading is the text census below.
- **One file of l3 in km's list**, `VIRL3/Transcribe.lean`: it does not compile against this tree's l2. In l3's own project it does, and there it was walked.
- **Six projects against this tree's own versions of the others.** deflate, k5, k7, l3, l4 and l5 are built, each in its own folder, against sibling projects at the earlier commit 859bce8b. km's list reads four of them again at this tree's versions (l3 without the one file). l4 and l5 were read only against the earlier ones.
- **928 files that are in no library:** attempts 613, probes 146, mutants 117, audit files and drivers 42, `s4` 10. They are run as scripts. One of them, `deflate/X5Driver.lean`, is the root of a program and has a compiled file, which was not walked.
- **Whether the kernel checked each proof.** The tool believes the compiled files.
- **Anything later.** This was run by hand and is not a check that runs on every change.

**The text census** covers all 2,225 files, comments and strings taken out, and sees no macro: 0 `axiom` declarations, 0 `native_decide`, 0 `implemented_by` or `extern`, 0 `opaque`. It found 343 `sorry`: 330 in the files that are in no library, and 13 in one that is, `Brownfield/DnS3Probe.lean`, whose 13 `example`s end in it and say so. It found 13 `bv_decide`, all in `s3/probes/BvControl.lean`; the name `Lean.reduceBool` 17 times, once in each project's `AuditControl.lean`, which prints its axiom on purpose; and one `unsafe`, in an attempt.

## The commits
- Brownfield was walked at 1522799689b3 on 2026-12-26, from 00:08 to 01:44. master had moved on by two merges, #182 and #193, which change no Lean file and no lake file.
- The 15 projects and km were walked on 2026-12-24 in checkouts of 7ae2f2436c6b and 4b666005fe61, which differ from 1522799689b3 in no Lean and no lake file outside brownfield.
- An earlier walk of brownfield at a9c89c85a766 read the same in each of the 130 parts: the same files, the same number of constants, the same verdict.

The logs of the runs and the scripts that made the lists are not in this tree. To do it again: build a project's library files, add two modules like the planted ones, and give the tool the list, `lake env lean --run axiom_walk.lean FILE.lean...`.

## The 29 files, all under `brownfield/Brownfield/`
- **Planted mistakes (24):** `GreenCaresWholeJRed` · `GreenCaresWholeJS3aRed` · `GreenCaresWholeJS3bRed` · `GreenCaresWholeJS3c1Red` · `GreenCaresWholeJS3c2aRed` · `GreenCaresWholeJS3c2bRed` · `GreenCaresWholeJS3c2cRed` · `GreenCaresWholeJS3c2dRed` · `GreenCaresWholeJS4aRed` · `GreenCaresWholeJS4c1Red` · `GreenCaresWholeJS4c2Red` · `GreenCaresWholeJV1Red` · `GreenCaresWholeJV2Red` · `GreenUnescWJRed` · `GreenUnescWJV1Red` · `GreenUnescWJV2aRed` · `GreenUnescWJV2bRed` · `GreenUnescWJV2cRed` · `GreenUnescWJV3Red` · `WrapReds` · `WrapReds2` · `WrapReds3` · `WrapReds4` · `WrapWitReds`
- **The record of a miss:** `S2B/X86SvStepsZCtl`
- **Never built:** `TL_cares_whole_cv`
- **The closed example of `crc32_z` and what imports it:** `S2B/X86WitCr` · `S2B/X86WitCrj` · `S2B/X86WitGenj`
