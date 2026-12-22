# RESULTS — the bytes do not change under master's compiler

The predictions are `PREDICTIONS-S4-MASTER.md`, pinned at 3bec0534 before master's compiler had emitted any of the three programs. This
page scores them, with its Addendum 1. It is a comparison and not a proof: the theorems stay about the compiler at 859bce8b, which `k7/` pins. *(2026-12-19, later: they are now proved over this tree's as well, `RESULTS-S4-MASTER-THEOREMS.md`.)*

**In one line:** the compiler on master (the sources at 2e1bf2ec) emits the same router, the same router without index checks, and the same
DEFLATE, instruction for instruction and byte for byte, as the compiler that the theorems are about.

So what the x86-64 runs of `RESULTS-S4-ROUTER.md` and `RESULTS-S4-DEFLATE.md` show of the bytes holds of master's compiler too.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| CM1 | three listings byte-equal to the pinned compiler's | **HOLDS** | 731 of 731, 651 of 651, and 14,173 and 11 of DEFLATE and its loop; the three sha256 are the pinned ones |
| CM2 | four images byte-equal to the committed ones | **HOLDS** | four of four, in the log of run s4m-006 (`same_images.sh`) |
| CM3 | nothing edited, no proof elaborated but those of the imported libraries | **HOLDS** | the project is made in a scratch directory; `EmitMaster.lean` has no theorem |
| MR1 | 25 for 24 in F's length test: exactly one line of the router's listing differs | **FALSE** | one instruction differs, but 695 of 732 lines: the new text had no length in the table, and every later address moved by 6 |
| MR2 | the same, with that text's length in the table (Addendum 1, pinned at 5ee79939) | **HOLDS** | 1 of 732 lines: `mov rax, 24` is `mov rax, 25` |

**Run it again:** `VIR=… SALTBUILD=… s4/s4-master.sh NAME WORK`, and the same with that run's `router.tsv` at the end for MR2. The
first run compiles `l3/` and `deflate/`'s source files over master's `l2/`, about three minutes; later ones take under a minute. Runs
s4m-004 and s4m-005-mr2 are the ones scored. The checkout they name, f22f3bcf, is a branch whose `compiler/`, `s3/`, `bridge/`, `l1/`,
`l2/`, `l3/VIRL3` and `deflate/VIRDeflate` are those of 2e1bf2ec, by `git diff`.

## What went wrong on the way
- The first run (s4m-001) did not find two names: the import list lacked the files that define them. The pinned page also names the wrong
  file for the DEFLATE step. It is `deflate/VIRDeflate/Dispatch.lean`, over `Step.lean`. No file of `deflate/VIRDeflate` differs between the
  two versions.
- The second (s4m-002) emitted the three listings, and then the script's comparison stopped on a pattern that read two program names as one.

- **The image comparison could not fail** until 2026-12-19, as a non-author read of this page found. The script printed that two images differ and still
  ended with `ok` and exit 0, and its four lines were in no log. It is now a script of its own, `same_images.sh`. With one byte of the
  compared `routeru` image changed it names that image and exits 1, where the old loop ended `ok`; with an image missing it
  exits 1 too. Run s4m-006 repeats the whole comparison with it, on the same sources: the three listings and the four images are equal.

## Limits
- **Three programs.** Nothing is said of a program that uses the fixed-width integers, which 859bce8b did not have.
- **The comparison is of the emitted program**, given one table of instruction lengths. It does not compare the two compilers' theorems.
- **Master moves.** This is a reading at 2e1bf2ec.
- Read by a non-author at 4fc45a7b (#168); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
