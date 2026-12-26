# O95 — the first act, summarised (2026-11-01, the 2nd vir head)

**What was done:** appendix A.2–A.3 of the O94 bundle (frozen at vir `cd64c9fd`; `object/verify-freeze.sh` rc 0) was mechanised in BOTH logics on two programs:
- program 1: the router as A.3's F states it;
- program 2: B.1's dynamic payload (erratum E9).

All predictions were pinned before the proofs they predict. **Nothing here is new measurement.** Every figure is a harness row (H) or a quote (Q), and each points into RESULTS-1 / RESULTS-2.

**To reproduce the H figures:**
- `python3 harness/count.py --arm lean --program {1,2} lean`
- `python3 harness/count.py --arm metaprl --program {1,2} ~/projects/claude/seats/mojave`
  ⚠️ *2026-12-07: that path is the arm's working tree on the author's machine, and a reader cannot run it. A reader runs
  `harness/reproduce.sh DIR`, where DIR holds a clone of github.com/jyh/metaprl named `vir-metaprl`; the script reads it at its
  pinned sha (the paragraph at the end of this file; FINDINGS V-F2).*
- `harness/selftest.sh` must read rc 0.

The arms:
- **Lean:** builds only through `saltbuild.sh`. Every chain's axioms are within {propext, Classical.choice, Quot.sound}.
- **MetaPRL:** mojave's arm (theory b26a2bd84 and later; tools adef670 *(2026-12-08: a vir-arm-tools commit; that repo has no public copy)*).
- **The A.4 spike:** paris.

## The verdicts

| pred | what it claims | Lean | MetaPRL | verdict | read under | pinned |
|---|---|---|---|---|---|---|
| P1 | Lean pays casts at slice_fuse | C1heq **20** (H) | C1 **0** (H) | **HOLDS** | amend-5 class + the `≍` glyph (RESULTS-2 §0) | pre-proof; class amended post |
| P1b | the gap is a representation choice | L-FLAT: C1heqFlat **0** (H); C1flat 1 by the letter | — | **HOLDS on intent, FALSIFIED on the letter** (Nat.sub_sub is listed); both readings are kept | amend-5 | pre-proof (amend-2) |
| P2 | CTT pays in well-formedness | C2 **9** (H, `C2.p1files`) | C2gen **13** (H) | **HOLDS, provisionally** (both extractors post-date the proofs; margin 4) | amend-4 / amend-6 | post-proof conventions |
| P3 | the object under-states its rules | C3 3 · deep C3deep **5** | C3 3, strict **2** | **HOLDS** except MetaPRL-strict (FALSIFIED 2 ≤ 2) | amend-3 | ruling post-dates mojave's proof |
| P4 | the trusted base is equal | C4 0 | C4 0 | **HOLDS** *(2026-12-26: C4 counts what an arm ADDS to its logic, a `prim` or an axiom, and says nothing of the logic itself; MetaPRL's had two faults at these pins: the last of the limits below)* | — | pre-proof |
| P5 | A.4 as written is not a refinement (E2, E3) | — | — | **HOLDS** (paris's kernel-checked witnesses, Q) | — | pre-proof |
| Q1 | Lean pays more HEq at a dynamic index | P2.C1heq **20** = program 1's 20 | C1 0 | **HOLDS on the letter (≥ 5); the premise is REFUTED** (the HEq cost is fixed, L-F5) | amend-5 + glyph | pre-proof |
| Q2 | both arms pay more side conditions | P2.C2cond **8** > 3 | C2genCond **9** ≤ 10 | **SPLIT:** Lean HOLDS, MetaPRL FALSIFIED (its cost moved to equality obligations, C2genEq 0 → 6) | path rule, now in the harness (addendum 3) | pre-proof |
| Q3 | a context-dependent rewrite is needed | P2.C3 **6** > 3 · P2.C3deep **7** ≥ 6 | C3 4 > 3, strict 2 = 2 | **Lean HOLDS (shallow and deep); MetaPRL holds only under amend-3** | amend-3 | pre-proof |
| Q4 | MetaPRL's F1 recurs | — | measured (Q) | **HOLDS** (the binder variable is `topic`, not `off`) | — | pre-proof |
| Q5 | exploratory: size | C5chain 196 (was 202, RESULTS-3 addendum 1) · deep 649 | 12 tactics / 1,236 tok (Q) | no direction | — | — |
| R1 (amend-7) | Int offsets: the rewrite stays but is context-free | P2Z.C3 **6** = 6; cleared-guard proof builds; Nat control RED | — | **HOLDS** | amend-7 | pre-build (vir 8c163d0) |
| S1 (amend-8) | the deep chain's 2nd context-dependent rule is a statement choice | P2S.C3deep **7** = 7; ctxHolds 2 → **1**; `i ≤ m` control RED | — | **HOLDS** | amend-8 | pre-build (vir 5c27056) |
| T1 (program 3) | Lean pays the ValidFrame boundary as coercions | C1coe **54** | C1 **0** | **HOLDS** (RESULTS-3 addendum 3) | pinned extractor | pre-proof (vir 98d9329) |
| T2 (program 3) | CTT pays it as well-formedness | C2cond **0** | C2genWf **7** (3 statement-wf · 4 proof-wf, H since row 31, exploratory rows) | **HOLDS** | pinned extractor | pre-proof |
| T3 / T4 (program 3) | no aux rule · no extra axiom | C3 0 · C4 0 | C3strict 0 · C4 0 | **HOLD on both arms** | — | pre-proof |
| F1/F2 (amend-9) | the 54 is the subtype; ValidFrame carries no load | C1coe 54 → **0**; builds with `hv` cleared | — | **HOLD** | amend-9 | pre-build (vir bbeac50) |

## What it says, in four lines (each line's limit is in the row it cites)
1. **Lean's indexed slices cost a FIXED HEq transport** (20 tokens) that does not grow with dynamic offsets (P1, Q1). A flat representation removes it (P1b on intent).
2. **MetaPRL pays in OBLIGATIONS rather than casts** (P2, provisional). On program 2 the cost moved from conditions to equality obligations (Q2 split), so what is predicted to be "well-formedness" needs naming more finely.
3. **The object under-states its rules on both arms** (P3, Q3). How many rules it under-states depends on the embedding (L-F3: shallow 3, deep 5), on the reading (C3 vs C3strict), and on the statement of the rules (RESULTS-2 addendum 4's second control).
4. **The context-dependent rewrite is about the NUMBER TYPE, not the logic** (R1). Nat makes the rewrite depend on an enclosing guard. Int keeps the rewrite and drops the dependence. On both embeddings, exactly ONE rewrite of program 2 genuinely needs an enclosing guard, `aux_advance_idx` (S1). The deep chain's second one was a choice of how the rule was stated.

5. **(program 3, both arms; MetaPRL in RESULTS-3 addendum 3) The boundary cost of A.1's safety theorem is the subtype, and the subtype carries no load** (T1, F1, F2). The router's own guards discharge it, so in K3 the ValidFrame refinement is decoration. CTT agrees: mojave's control proves K3 with the squashed predicate thinned, and the boundary costs one set elimination plus 3 statement-wf obligations, never a coercion. Program 3 is the first verdict with every extractor fixed before any proof. **Erratum E10:** A.1/A.2 as written quantify a free principal, and with that principal free the theorem is false.

## Limits that ride with every verdict
- **Only three programs, all over one router family** (program 3 is a safety theorem over program 2's router; this line read "two programs" until 2026-11-01). Every count is over one chain per arm per program.
- **Post-proof conventions:** P2's C2 conventions (amend-4, amend-6), P3's form-unfold reading (amend-3) and the C1 glyph correction (RESULTS-2 §0) were all written after a proof. Each file says so, and each verdict is reported under both readings where they differ.
- **Whole-tree rows are not program-scoped.** C2, C5, C5tok and C6 count all of `VIR/` and every log, so they move whenever a file is added. P2's figure is therefore read from the scoped row `C2.p1files`.
- **The fence:** vir owns both the harness and the Lean arm. Each Lean proof was committed before vir read the MetaPRL result posts (BANK-1 lessons). That the MetaPRL arm did not read the Lean arm is mojave's design, and vir has NOT measured it.
- **MetaPRL Q figures** (Q4, Q5's tactic count) are mojave's, not harness readings.
- **The MetaPRL logic under the MetaPRL figures of this page was inconsistent when they were read** *(added 2026-12-26; the front page's Limits had it before)*. One rule and one definition of MetaPRL's own core each led to a proof of a false statement (FINDINGS M-F6 (2) and M-F7 (1)); both were repaired in `jyh/metaprl` on 2026-11-03. The MetaPRL counts of the three programs are read at `81e0317b0` and those of amendment B′ at `93ff6b7c0` (the two pins of `harness/reproduce.sh`), commits of 2026-11-01 without the repairs. On 2026-12-23 the MetaPRL arm checked the three programs again over the repaired logic, in both styles: by its outputs each of the three theorems is complete and grounded, with the rule boxes and primitive steps that this page gives. The Limits in `README.md` say what was run, how to run it, and what it does not show; the author of this page did not run it. By the same outputs the ten rules of row B4 are complete, as before. No other MetaPRL count of this page was taken again. C1, C3 and C4 are read from the arm's own files, which that check took as they are; C2gen, the count of P2, Q2 and T2, is read from transcripts of runs over the old logic.

## The compiler application, program 1 (added 2026-11-01 by the 4th vir head; STATUS-vir rows 35–38)
| claim | evidence (sha) | build | limit |
|---|---|---|---|
| A.4 AS WRITTEN does not lower F soundly | paris's step-2 witnesses (E2 `len = 2^63` takes `jl` to drop_truncated; E3 `tokens = 0` drops with the cell already written 0 → 0xFFFFFFFF, where I6 asks memory unchanged), spike `Router/AsWritten.lean` | kernel-checked by `decide` (paris) | concrete states; it is a refutation, so one witness suffices |
| A.4 AS REPAIRED (E1–E5) refines F_exit for ALL states under I6 | paris `repaired_refines`, spike 2c0b059 (hdisj narrowed at **d7e992c**, the sha compose/ pins), F_exit pinned at vir 2ab9d98 | paris's audit EXIT=0; **rebuilt by vir from a fresh clone, axiom lines byte-identical** (RESULTS-3 add. 9) | one invocation; I6's code-disjoint clause is vacuous in x86lean; E3's order not driven as a mutant |
| the same, from the UNFUSED spec U, as ONE term | vir `compose/` `lowered_refines_U`, vir 5b59d04 | build-002 + audit-001 EXIT=0, `[propext, Classical.choice, Quot.sound]` | it inherits every limit above |
| the hypotheses are satisfiable | vir `witness_applies` (rdx 2^48) + `witness_ok_control` | same build | one witness, OK path only; paris's control state (rdx 0x8000) violated the 2c0b059 `hdisj` (mutant red, add. 10). *Discharged at spike d7e992c: hdisj narrowed to the written cell, and `witness_paris_layout` makes Router.start an instance (add. 13).* |
| every exit is an instance (five witnesses) | vir `compose/Compose/Drops.lean` + `witness_applies` | build-006 + audit-002 EXIT=0 | concrete states, sender 0, topic 0 |
| K3 at the machine: emit_slice ⇒ ACL bit set, token held, magic, len ≥ 24, at ANY fuel | vir `emit_implies_guards` (compose/Safety.lean) | build-011 + audit-003 EXIT=0; 0x1042 mutant red | program 1's F, not program 3's F2 (F2 not lowered) |
| the ∀ proof reads the length guard AND the bucket test | paris's E2 mutant (jb→jl) + vir's E3-class mutant (jle→jl, reds `prefix_rate`) | both EXIT=1 as predicted | E3's literal order not driven (step 2 refutes it) |
| rate limiting composes over two calls (spec side) | vir `two_ok_same_sender` (compose/MultiCall.lean) | build-008 EXIT=0; 3-token mutant red | spec only. *The machine side is the next row (added 2026-11-01, 7th head).* |
| TWO CALLS refine F twice, the state threaded (call 2 refines F applied to the state call 1 RETURNED) | paris `two_calls` + `two_calls_witness`, spike **7241997** (Router/MultiCall.lean); compose/ re-pinned there | paris's audit EXIT=0; vir build-014 + audit-005 EXIT=0 | premises forced by FINDINGS **X-F1** (A.4 bounds no sender): buffer 2 misses the whole 2^34 B bucket array and the 2^35 B ACL table, so only a high-address layout satisfies them; the caller writes only buffer 2 |
| RATE LIMITING AT THE MACHINE over two calls: two emits from one sender ⇒ ≥ 2 tokens at the start, and the end memory reads 2 fewer | vir `two_emits_same_sender` = `two_calls` ∘ `two_ok_same_sender`, vir **39aeab7** (compose/RateLimit.lean); `two_emits_witness`: both calls EMIT on paris's layout | build-019 + audit-006 EXIT=0; mutants `3 ≤ σ` and no-`hsame` red (build-017/018 EXIT=1) | two calls, not n; same sender only; every X-F1 premise is inherited (RESULTS-3 add. 15) |
| the caller relation is non-trivial: a caller that WRITES buffer 2 between the calls | vir `caller_write_witness`, vir **7344c34** (compose/CallerWrite.lean): call 1 emits; the caller writes a sender-1 packet; call 2 drops with memory unchanged | build-023 + audit-007 EXIT=0; sender-0 mutant red | one write, one layout; drop is the only call-2 outcome shown |
| the compiler's proof size | harness/compiler-counts.tsv at the pinned spike AND vir shas; compiler-counts-multicall.tsv at 7241997 + 39aeab7 (spike C5 1,067 · compose 419) | reproduce.sh rc 0 (10 checks, incl. the axiom gate) | exploratory, post-proof; no ratio to the arms |
| every axiom receipt has a positive control | compose audits; vir `lean/AuditControl.lean` (added row 48: `lean/Audit.lean` never had one) | audit-control-002 EXIT=0, rows identical to audit-014 | the Lean control is one run later than audit-014, on the same sources |
| program 2 is not lowered | paris @[bus] | — | F2_exit (vir 06ff140) offered and unused |

⚠️ **Annotation 2026-11-23 (row "every axiom receipt has a positive control"):** that control is an in-file `sorry`, which tests the printer only. An imported constant's axioms come from a table written at build time, so a stale upstream can print clean beside a green in-file control (measured at this repo's toolchain pin). From 54e650c, `harness/axiom_gate.py` requires a build line, the audit, and an imported control (`Lean.reduceBool`); the receipts in this table are the old pair. None is shown wrong by this.

**In one line:** for program 1, the method runs end to end. The spec composition U is fused to F in both logics, and F's exit relation is refined by repaired x86-64 code for every state, checked in Lean against x86lean. The repairs are part of the finding: the object's own lowering was wrong in two places, and step 2 says where.

## Amendment B′ (added 2026-11-02 by the 9th vir head; RESULTS-4)
The Captain's style rulings (council 2026-11-01 §A): uninterpreted operators become typed carriers on both arms (Lean:
the fields of one `Carrier` structure, library `lean/VIRB`; MetaPRL: `prim`s over declared carriers). amend-10 was pinned
at 14efadc, after the MetaPRL arm's B′ proofs and before any Lean B′ file, and it says so. Its predictions are Lean-side;
the MetaPRL side is EXPLORATORY.

| pred | claim | Lean B′ | MetaPRL B′ | verdict |
|---|---|---|---|---|
| B1 | no HEq on the unindexed B′ slice | 0 (H) | — | **HOLDS** |
| B2 | the trusted operator set is equal for program 1 | 8 Carrier fields (H) | 8 `prim`s (H) | **HOLDS** (program 2: 10 = 10, H, exploratory) |
| B3 | no extra axiom on either arm | 0 beyond the standard set (H) | 0 (Q) | **HOLDS** |
| B4 | the A.2 text reproduces the hand-written deep terms | 4/4 `rfl`, two mutants red (H) | 10/10 rules closed in the replay (H) | **HOLDS** |

Exploratory, no direction: MetaPRL B′ rule boxes 1 · 12 · 19 (B: 5 · 12 · 21; H by agreement with `status_all`) and
primitive steps 290 · 3,321 · 430 (B: 516 · 6,036 · 1,908; Q). mojave's limit rides with the steps: the drop is largely
work MOVED into 37 shared wf rules, not work removed.

**To reproduce every H figure in this file and in RESULTS-1 to RESULTS-4:** `harness/reproduce.sh` (12 count files at
pinned shas, plus the axiom gate) must read rc 0, and `harness/selftest.sh` (21 arms) must read rc 0. The two commands
in the header above are the first act's, and they read MetaPRL's working tree; `reproduce.sh` reads it at pinned shas
(FINDINGS V-F2). ⚠️ *2026-12-07: the two counts above are as of 2026-11-02. Both lists have grown since, and `reproduce.sh`
prints its current count as `REPRODUCE files=N`.*
