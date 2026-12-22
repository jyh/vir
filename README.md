# vir — a Verification IR, measured in two logics

Archived: [10.5281/zenodo.23870938](https://doi.org/10.5281/zenodo.23870938) (v0.1.0, the first public snapshot).

vir is a campaign, not a library. It takes ONE frozen object, the appendix of the O94 paper
(*verification agents* and the spec-first method), and mechanises it in two logics, Lean 4 and
MetaPRL's Computational Type Theory. The aim is to MEASURE where each logic pays, rather than argue it.
The predictions of where each arm pays were written and committed before either arm's first proof.

## The frozen object
`object/` holds the paper's appendix A.1–A.4 and its §5 exhibits, byte-exact line ranges of the paper's
source at the build named in `object/MANIFEST.md`, frozen at **60077d3**. Nothing in `object/*.tex` is ever
edited. An erratum is a separate file, `errata/ERRATA.md` (E1–E10).
Every later frozen object has its own errata file in `errata/`. Each erratum lists the sentences it corrects and leaves them as
written. Since 2026-12-07, SUMMARY-compiler, REVIEW-O95-2026-11, MAP-router-and-L4 and FINDINGS carry dated routes to the errata
whose sentences they copy; no census of every erratum against every reader document has been run. *(2026-12-08, O88: two more, ERRATA-DECLARATIONS for the pinned `DECLARATIONS-*.md` files and ERRATA-INPUTS for the frozen `inputs/` files.)* The files: ERRATA-L1 to ERRATA-L5 (the layer objects; L4-E2-N4.md
writes out L4-E2's part 4), ERRATA-DEFLATE (OBJECT-DEFLATE and its appendix S), ERRATA-COMPILER (the Lean arm's compiler
statements and the public sentences that cite them), ERRATA-NOCHECK and ERRATA-NOCHECK-ENTRY (the two option (iv) objects),
ERRATA-MODINT (OBJECT-MODINT, whose "beside it" means this directory) and ERRATA-SURFACE (OBJECT-SURFACE-L1). *(2026-12-08, O88: and ERRATA-PREDICTIONS, for the frozen `predictions/` files.)* *(2026-12-08, row 950: and ERRATA-STAMPS, for the writing stamps in dated records that have no errata file of their own. The stamp census that found them is `errata/stamps/`.)* *(2026-12-08, row 952: and one outside this directory, `l4/C5-NOTES-SEALED-ERRATA.md`, beside the sealed `l4/C5-NOTES-SEALED.md` it corrects.)*
- A.1 the ontology · A.2 the grammar and four rules · A.3 three rewrites and the fused term (the router)
- A.4 a hand lowering of the fused router to x86-64 assembly

The paper is [arXiv:2611.02285](https://arxiv.org/abs/2611.02285) (v1, 2026-11-01). Its posted source holds the §5 exhibits byte for byte and A.1 to A.3 line for
line. Its A.4 is the listing with the defects of errata E1, E2, E3 and E5 repaired, and a paragraph on
what is checked of it; `object/` keeps A.4 as it was frozen. *(Compared 2026-12-21; until then this page said that
the paper was not yet posted.)*

## The preregistered predictions
`predictions/PREDICTIONS.md`, committed at **520cd76** before any proof existed in either arm. Its first lines
say so. The five predictions are:
- **P1:** Lean pays transport casts at `slice_fuse`.
- **P1b:** that cost is a representation choice.
- **P2:** CTT pays in well-formedness obligations.
- **P3:** the object under-states its rules.
- **P4:** the trusted base is equal.
- **P5:** A.4 as written is not a refinement.

The counts that score them (C1–C6) are defined in the same file. Every later change is a new dated file,
`PREDICTIONS-amend-<n>.md`, which states which proofs it was written after. amend-1 is at 04447e3 and
amend-2 at 032fcbb, both before any proof. Programs 2 and 3 were pinned before their own proofs: Q1–Q5 at
a7cf800, T1–T5 at f088663. The first Lean proof is dd642ca.

## The arms
- **Lean** (`lean/`, this repo): shallow and deep embeddings, indexed (L-IDX) and flat (L-FLAT) slices.
  Every build ran through one wrapper and is judged only by its `EXIT=` line. `lean/out/` holds the
  `#print` terms and `#print axioms` output the counts are read from.
- **MetaPRL** (the `mojave/vir-arm` branch of `github.com/jyh/metaprl`, pushed after this repository): the same three programs in CTT.
  *(2026-12-08: the arm's later branch names in this repository's files, such as `mojave/vir-surface`, `mojave/vir-l5` and `mojave/slang`, are its local branches, not branches at the public forge (16 of the 18 branch names; `mojave/vir-s1b` and `mojave/vir-arm` are public). The shas that RESULTS-11 and RESULTS-14 score are reachable from the public branch `mojave/vir-s1b`. Whether every sha named beside the other sites is reachable has not been measured; a sha found to resolve nowhere public is marked where it is named.)*
- **The compiler spike** (a branch of `github.com/jyh/x86lean`, pushed after this repository): A.4 against x86lean's semantics.
  `compose/` joins its refinement theorem to the Lean arm's specification: one theorem from the router's
  meaning to the machine. It pins the spike at adbf22f (branch `spike/o95-router`) and builds through the same
  wrapper (compose/logs/build-024, audit-008: `EXIT=0`).
  *(2026-12-08: six prose files cite the spike's PRIVATE shas: RESULTS-1, RESULTS-3, REVIEW-O95-2026-11, SUMMARY-first-act, inputs/vir-program-inputs.md:32 and virp/STAGE-2-SEPARATION.md:17 (the last four named after a non-author read): it was built in a tree with no remote. SPIKE-SHA-MAP.tsv maps each of its 13 commits to its public rewrite on `spike/o95-router` (adbf22f among them); no Lean statement or proof differs between a pair.)*

The two proof arms were built by different agents. Neither read the other's proofs before its own were
committed. For the Lean arm this is recorded in `SUMMARY-first-act.md`, which also says what was not measured.

## Where to start
1. `SUMMARY-first-act.md`: every verdict, with its count, the reading it is scored under and when that
   reading was pinned.
2. `SUMMARY-compiler.md`: the compiler from VIR source to x86-64 over x86lean (amend-23 §K), DEFLATE through it, and the
   results proved beside its scoreboard, each with its limit and its record (each one is in the axiom audit
   `k7/Audit.lean`, run as k7-audit-011). This is the Lean arm only.
3. `RESULTS-1.md` … `RESULTS-18.md`: the measurements and their addenda.
4. `FINDINGS.md`: what each arm found about the object and about itself.
5. `REVIEW-O95-2026-11.md`: the open questions.

To re-derive every committed count file from the artifacts, run `harness/reproduce.sh <metaprl-root>`.
It extracts counts only and does not rebuild. `harness/selftest.sh` shows that the extractor can fail.
To re-check the axiom receipts by BUILDING, run `PRIO=P1 python3 harness/triple_drive.py <a scratch dir outside the repo>`: it
finds every lake project and `Audit*.lean`, builds and audits each through its `logged-build.sh`, gates each audit with
`harness/axiom_gate.py`, and prints the table recorded in `harness/TRIPLE-CENSUS-2026-11-25.md` (addendum). `--dry-run` lists
the population without building, and refuses a project that has not exactly one build wrapper, or has no `AuditControl.lean`. It does not ask whether they work: that is
the real drive's to show, and `axiom_gate.py`'s. `reproduce.sh` and `.github/workflows/harness.yml` run that dry run. It read
15 projects and 17 audits at 2def5d8, and with `km/` 16 and 18. *(From #172, 2026-12-19, until `km/` got its wrapper and its control on 2026-12-21, the dry run
refused `km/`, so `reproduce.sh` ended rc 1 on that check.)* Use a checkout of its own for the real drive: `km/` rebuilds `k5/`, `k7/`, `l3/` and `deflate/` in place.

## Limits (each one rides with the verdicts it bounds)
- Three programs, all from one router family, and one proof chain per arm per program.
- Some counting conventions were written after a proof (amend-3, amend-4, amend-6, and the `≍` glyph
  correction in RESULTS-2 §0). Each file says so, and verdicts are reported under both readings where
  the readings differ.
- **FINDINGS X-F1: A.4 never bounds the sender.** The ACL table and the bucket array are indexed by an
  unbounded 32-bit sender, so they span 2^35 and 2^34 bytes. The compiler theorem therefore needs a
  layout at high addresses. This is a property of the frozen object, not of the proof.
- The two-call theorem covers two calls, not n. Between the calls, the caller writes only the second
  call's buffer.
- A.4 *as written* is refuted (P5, errata E2 and E3). The refinement theorem is about A.4 with the
  defects of errata E1–E5 repaired.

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
This repository's history was rewritten once, on 2026-11-01, before its first push. The rewrite removed
session trailers from 10 commit messages and replaced home-directory, scratch and internal-log
references with placeholders (`~/fleet/`, `<scratch>/`, `@[bus]`), including inside committed build logs.
It also dropped one tracked `.pyc`. Nothing else in any file was changed. Author and commit dates are the
originals. Prose in the tree cites pre-rewrite shas, which `PREREGISTRATION-SHA-MAP.tsv` resolves (old sha, new sha, original author date, role, subject; one row per commit).

Licence: Apache-2.0.
