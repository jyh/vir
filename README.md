# vir — a Verification IR, measured in two logics

Archived: [10.5281/zenodo.23870938](https://doi.org/10.5281/zenodo.23870938) (v0.1.0, the first public snapshot).

vir is a campaign, not a library. It began with ONE frozen object, the appendix of the paper below
(*verification agents* and the spec-first method), and mechanised it in two logics, Lean 4 and
MetaPRL's Computational Type Theory. The aim is to MEASURE where each logic pays, rather than argue it.
The predictions of where each arm pays were written and committed before either arm's first proof.
Between 2026-11-02 and 2026-11-30 eleven more objects were frozen, with predictions for each: five language layers
(L1 to L5), the DEFLATE decoder, a compiler to x86-64, fixed-width modular integers, two on compiling without index
checks (for a program that has a proof, and behind an entry check for a caller that has none), and L1 in surface syntax. Some are built in one logic only.
`brownfield/` is a later layer of its own: C functions from open-source projects through the compiler, with its own predictions and record. Its proofs are in Lean only.

## The frozen object
`object/` holds the paper's appendix A.1–A.4 and its §5 exhibits, byte-exact line ranges of the paper's
source at the build named in `object/MANIFEST.md`, frozen at **60077d3**. Nothing in `object/*.tex` is ever
edited. An erratum is a separate file, and every later frozen object has its own errata file. Each erratum lists the
sentences it corrects and leaves them as written.

| errata file | what it corrects |
|---|---|
| `errata/ERRATA.md` (E1–E10) | the frozen object, `object/` |
| `errata/ERRATA-L1.md` to `ERRATA-L5.md` | the five layer objects; `errata/L4-E2-N4.md` writes out part 4 of L4-E2 |
| `errata/ERRATA-DEFLATE.md` | OBJECT-DEFLATE and its appendix S |
| `errata/ERRATA-COMPILER.md` | the Lean arm's compiler statements and the public sentences that cite them |
| `errata/ERRATA-NOCHECK.md`, `ERRATA-NOCHECK-ENTRY.md` | the two objects on compiling without index checks |
| `errata/ERRATA-MODINT.md` | OBJECT-MODINT, which says that an erratum is a file "beside it"; the file is in `errata/` |
| `errata/ERRATA-SURFACE.md` | OBJECT-SURFACE-L1 |
| `errata/ERRATA-DECLARATIONS.md` (2026-12-08) | the pinned `DECLARATIONS-*.md` files |
| `errata/ERRATA-INPUTS.md` (2026-12-08) | the frozen `inputs/` files |
| `errata/ERRATA-PREDICTIONS.md` (2026-12-08) | the frozen `predictions/` files |
| `errata/ERRATA-STAMPS.md` (2026-12-08) | the writing stamps in dated records that have no errata file of their own; the census that found them is `errata/stamps/` |
| `l4/C5-NOTES-SEALED-ERRATA.md` (2026-12-08) | the sealed `l4/C5-NOTES-SEALED.md` beside it; outside `errata/` |
| `brownfield/object-CARES/ERRATA-CARES.md` | the c-ares sources of the brownfield layer, beside them; outside `errata/` too |

Since 2026-12-07, SUMMARY-compiler, REVIEW-O95-2026-11, MAP-router-and-L4 and FINDINGS carry dated routes to the errata
whose sentences they copy; no census of every erratum against every reader document has been run.

The frozen object holds:
- A.1 the ontology · A.2 the grammar and four rules · A.3 three rewrites and the fused term (the router)
- A.4 a hand lowering of the fused router to x86-64 assembly

The paper is [arXiv:2611.02285](https://arxiv.org/abs/2611.02285) (v1, 2026-11-01). Its posted source holds the §5 exhibits byte for byte and A.1 to A.3 line for
line. Its A.4 is the listing with the defects of errata E1, E2, E3 and E5 repaired, and a paragraph on
what is checked of it; `object/` keeps A.4 as it was frozen. *(Compared 2026-12-21; until then this page said that
the paper was not yet posted.)*

## The preregistered predictions
`predictions/PREDICTIONS.md`, committed at **520cd76** before any proof existed in either arm. Its first lines
say so. The six predictions, each with its outcome from `SUMMARY-first-act.md`, are:
- **P1:** Lean pays transport casts at `slice_fuse`. Outcome: HOLDS (read under the amend-5 class + the `≍` glyph).
- **P1b:** that cost is a representation choice. Outcome: HOLDS on intent, FALSIFIED on the letter; both readings are kept.
- **P2:** CTT pays in well-formedness obligations. Outcome: HOLDS, provisionally (both extractors post-date the proofs; margin 4).
- **P3:** the object under-states its rules. Outcome: HOLDS except MetaPRL-strict (FALSIFIED 2 ≤ 2); read under amend-3.
- **P4:** the trusted base is equal. Outcome: HOLDS (C4 is 0 on both arms; for the MetaPRL logic itself, see Limits).
- **P5:** A.4 as written is not a refinement. Outcome: HOLDS (two witnesses, for E2 and E3, checked by the Lean kernel in
  `Router/AsWritten.lean` of the compiler spike).

The counts (C1–C6) are defined in the same file; P5 is scored by a refinement check. Every later change to a prediction
is a new dated file, `PREDICTIONS-amend-<n>.md`, which states which proofs it was written after. Some changes to how a
count is read are in RESULTS files instead, among them the `≍` glyph (RESULTS-2 §0) and the path rule (its Addenda 1
and 3). amend-1 is at 04447e3 and amend-2 at 032fcbb, both before any proof. Programs 2 and 3 were pinned before their
own proofs: Q1–Q5 at a7cf800, T1–T5 at f088663. The first Lean proof was committed at cbd38b2, not yet built; dd642ca is
the first green build. For these three programs the order is shown by commit dates and ancestry: this repository and the
MetaPRL arm's branch were first pushed on 2026-11-01, after the proofs were committed.

## The arms
- **Lean** (`lean/`, this repo): shallow and deep embeddings, indexed (L-IDX) and flat (L-FLAT) slices.
  Every build ran through one wrapper (`saltbuild.sh`, not in this repository) and is judged only by its `EXIT=` line.
  `lean/out/` holds the `#print` terms and `#print axioms` output the counts are read from.
- **MetaPRL** (the `mojave/vir-arm` branch of `github.com/jyh/metaprl`, pushed after this repository): the same three programs in CTT.
  The arm's files for layers L1 to L5, a sorted language type, L1 in surface syntax and the first stage of a compiler are
  on the public branch `mojave/vir-s1b`.
  *(2026-12-08: the arm's later branch names in this repository's files, such as `mojave/vir-surface`, `mojave/vir-l5` and `mojave/slang`, are its local branches, not branches at the public forge (16 of the 18 branch names; `mojave/vir-s1b` and `mojave/vir-arm` are public). The shas that RESULTS-11 and RESULTS-14 score are reachable from the public branch `mojave/vir-s1b`. Whether every sha named beside the other sites is reachable has not been measured; a sha found to resolve nowhere public is marked where it is named.)*
  *(2026-12-22: it has been measured since, for the `.md` files. `errata/shas/` holds a census of their shas, by whether the public can open the commit.)*
- **The compiler spike** (a branch of `github.com/jyh/x86lean`, pushed after this repository): A.4 against x86lean's semantics.
  `compose/` joins its refinement theorem to the Lean arm's specification: one theorem from the router's
  meaning to the machine. It pins the spike at adbf22f (branch `spike/o95-router`) and builds through the same
  wrapper (compose/logs/build-025, audit-009, audit-control-001: `EXIT=0`).
  *(2026-12-08: six prose files cite the spike's PRIVATE shas: RESULTS-1, RESULTS-3, REVIEW-O95-2026-11, SUMMARY-first-act, inputs/vir-program-inputs.md:32 and virp/STAGE-2-SEPARATION.md:17 (the last four named after a non-author read): it was built in a tree with no remote. SPIKE-SHA-MAP.tsv maps each of its 13 commits to its public rewrite on `spike/o95-router` (adbf22f among them); no Lean statement or proof differs between a pair.)*

The two proof arms were built by different agents. For programs 1 to 3, `SUMMARY-first-act.md` records that each Lean
proof was committed before its author read the MetaPRL arm's result posts. The MetaPRL arm's design was not to read the
Lean arm; whether it kept to that was not measured. In the later layers and in the compiler arm some designs and proofs did reach the other arm
before its own were committed. `FINDINGS.md` (V-F5, V-F7, V-F10, V-F11, M-F12, M-F14) and `RESULTS-10.md` record such
cases, and RESULTS-6, RESULTS-8, RESULTS-10 and RESULTS-17 label the cells concerned INFORMED.

## Where to start
1. `SUMMARY-first-act.md`: every verdict on programs 1 to 3 and on their typing amendment B′, with its count, the reading
   it is scored under and when that reading was pinned. The verdicts of the later predictions are in the RESULTS files.
2. `SUMMARY-compiler.md`: the compiler from VIR source to x86-64 over x86lean (amend-23 §K), DEFLATE through it, and the
   results proved beside its scoreboard, each with its limit and its record. The axioms of the theorems it names are
   printed by a project's `Audit.lean` or in the file that proves them. Some of its driver theorems were vacuous as
   stated, and it names the theorems that replace them (`errata/ERRATA-COMPILER.md`, E-C2). This is the Lean arm only.
3. `RESULTS-1.md` … `RESULTS-18.md`: the measurements and their addenda. `s4/RESULTS-S4-*.md`: the compiled DEFLATE and
   router as machine code, tested on an x86-64 processor, and the theorems at the test's own addresses.
4. `FINDINGS.md`: what each arm found about the object and about itself.
5. `REVIEW-O95-2026-11.md`: what was open at each review; its last section is of 2026-12-07.
6. `brownfield/README.md`: C functions from open-source projects (zlib, OpenBSD, musl, c-ares, sudo) through the VIR
   compiler to x86-64. A separate layer, with its own record.

To re-derive the committed count files from the artifacts, run `SPIKE=<x86lean clone> harness/reproduce.sh DIR`, where DIR
holds a clone of github.com/jyh/metaprl named `vir-metaprl`. It extracts counts only and does not rebuild. On public
clones it goes through forty count files and then stops with rc 2 at `harness/metaprl-counts-mk4-s2.tsv`, whose MetaPRL
commit is not public. Two of the forty (`l1/out/counts-w3m-ii.tsv` and `counts-w3m-iii.tsv`) read DIFF there for the same
reason. The checks after the stop do not run: four more count files, the axiom receipts and the dry run described below.
`harness/selftest.sh` shows that the extractor can fail.
To re-check the axiom receipts by BUILDING, run `PRIO=P1 python3 harness/triple_drive.py <a scratch dir outside the repo>`: it
finds every lake project and `Audit*.lean`, builds and audits each through its `logged-build.sh`, gates each audit with
`harness/axiom_gate.py`, and prints the table recorded in `harness/TRIPLE-CENSUS-2026-11-25.md` (addendum). The build
needs the wrapper `saltbuild.sh`: each `logged-build.sh` looks for it beside the clone, or at the path in `SALTBUILD`, and
stops without it. `--dry-run` lists
the population without building, and refuses a project that has not exactly one build wrapper, or has no `AuditControl.lean`. It does not ask whether they work: that is
the real drive's to show, and `axiom_gate.py`'s. `reproduce.sh` and `.github/workflows/harness.yml` run that dry run. It read
15 projects and 17 audits at 2def5d8, with `km/` 16 and 18, and with `brownfield/` 17 and 20. *(From #172, 2026-12-19, until `km/` got its wrapper and its control on 2026-12-21, the dry run
refused `km/`, so `reproduce.sh` ended rc 1 on that check.)* Use a checkout of its own for the real drive: `km/` rebuilds `k5/`, `k7/`, `l3/` and `deflate/` in place.

## Limits (each one rides with the verdicts it bounds)
- The first act has three programs, all from one router family, and one proof chain per arm per program.
- Some counting conventions were written after a proof, among them amend-3, amend-4, amend-5, amend-6, the `≍` glyph
  correction in RESULTS-2 §0, and the path rule in its Addenda 1 and 3, which decides Q2 for the MetaPRL arm. Each file
  says so, and verdicts are reported under both readings where the readings differ.
- **FINDINGS X-F1: A.4 never bounds the sender.** The ACL table and the bucket array are indexed by an
  unbounded 32-bit sender, so they span 2^35 and 2^34 bytes. The two-call theorem therefore needs a
  layout at high addresses; the one-call theorem does not (`witness_paris_layout` in `compose/Compose/Drops.lean`).
  This is a property of the frozen object, not of the proof.
- The two-call theorem covers two calls, not n. Between the calls, the caller writes only the second
  call's buffer.
- A.4 *as written* is refuted (P5, errata E2 and E3). The refinement theorem is about A.4 with the
  defects of errata E1, E2, E3 and E5 repaired. E4 is not repaired: among the theorem's premises are a topic below 64
  (for a message of 24 bytes or more) and a buffer that does not overlap the sender's bucket cell.
- **The MetaPRL logic that `mojave/vir-arm` is built on was inconsistent** (FINDINGS M-F6 and M-F7). One rule and one
  definition of its core each led to a proof of a false statement. Both were repaired in `jyh/metaprl` on 2026-11-03,
  after this branch. Before this note, no record here said that the three programs or their typing amendment B′ were checked again over the repaired logic. The later
  MetaPRL layers are scored on a base that has the repairs.
  *(2026-12-24: on 2026-12-23 the MetaPRL arm checked the three programs again over the repaired logic, in style B and in B′: `jyh/metaprl` at `914442dc`,
  which has both repairs, with `theories/vir` of `81e0317b0` (B) and of `93ff6b7c0` (B′), both on `mojave/vir-arm`. By its outputs each of `router_fuse`,
  `router2_fuse` and `route_acl_safe` reads "a complete grounded proof" in both styles, with the rule boxes and primitive steps that `SUMMARY-first-act.md` gives for
  the first check, and neither repaired item is among the axioms and definitions that MetaPRL lists under them, on the old base or on the new one. The files of
  that check are not published; the author of this page read its outputs and did not run it. To run it: clone `jyh/metaprl` at `914442dc` with
  `jyh/libmojave` at `ce274606` beside it, linked as `metaprl/libmojave`; `git checkout 81e0317b0 -- theories/vir` (or `93ff6b7c0`); run `omake` once, set `THEORIES = vir`
  in `mk/config`, run `omake` again; then in `editor/ml/mp -batch`: `cd "/vir/vir";; check_all ();;`, and the same for `vir2` and `vir3`. That run gives the number of
  dependencies, not their names: the list of axioms and definitions was read from a shell in which two print lines of `check` (`support/shell/shell_core.ml`) were changed, on the old base
  with `jyh/metaprl` commit `131f73bf4` applied as well (that change is public); the change to the two print lines is not published. "Repaired" means that the two known
  faults are gone, not that the logic is proved consistent. The check ran on one machine with one OCaml version (5.4.1), and it replayed the proofs: no statement was
  judged again.)*
- **No check that runs on a change reads the axioms of the Lean files.** `AXIOM-WALK.md` says what was read once, by hand, for axioms beyond the usual three
  (1,269 of the 1,298 entries in the lists of library files, none found), and which files were not read.

## The typing amendment B → B′
`predictions/PREDICTIONS-amend-10.md` (14efadc) declares a second scoring in a new typing style: the VIR's
uninterpreted operators become `prim`s over typed carriers on the MetaPRL side, and the fields of one `Carrier`
structure on the Lean side (`lean/VIRB/`, a separate library). It was written after the MetaPRL arm's B′ proofs and
before any Lean B′ file existed, and it says so. Its Lean-side predictions B1–B4 are scored in `RESULTS-4.md`.
B4 is the A.2 transcription check: `harness/transcribe_lean.py` parses the appendix's and the inputs' text into the
deep embedding and checks it against the hand-written terms by `rfl`. The MetaPRL arm's B′ commits are public
(jyh/metaprl `mojave/vir-arm` = 93ff6b7c0), and since 2026-11-02 its counts are harness rows (RESULTS-4 addendum 2).
Primitive steps stay quoted.

## History
This repository's whole history was rewritten once, on 2026-11-01, before its first push. The rewrite removed
session trailers from 10 commit messages and replaced home-directory, scratch and internal-log
references with placeholders (`~/fleet/`, `<scratch>/`, `@[bus]`), including inside committed build logs.
It also dropped one tracked `.pyc`. Nothing else in any file was changed. Author and commit dates are the
originals. Prose in the tree cites shas from before this rewrite, which `PREREGISTRATION-SHA-MAP.tsv` resolves (old sha, new sha, original author date, role, subject; one row per commit).

Eight later branches were rewritten before their own first push, to take out home paths, build-host names and internal
references. `DEFLATE-SHA-MAP.tsv` (three branches), `L4-SHA-MAP.tsv`, `RESULTS17-SHA-MAP.tsv`,
`ERRATA-COMPILER-SHA-MAP.tsv`, `HEADLINE-APPS-SHA-MAP.tsv` and `BROWNFIELD-SHA-MAP.tsv` (the brownfield layer, 2,134 commits, landed in two parts) map their old shas, which some prose still cites.

The mechanisations and the harness were written by Claude models of Anthropic under Jason Hickey's direction; the co-author lines of the commits name them.

Licence: Apache-2.0. The C taken from other projects, under `brownfield/object-*/`, is under those projects' own licences; each licence is beside its source or in the file (`brownfield/README.md` says where).
