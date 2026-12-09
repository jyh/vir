# HEADLINE-APPS — applications per L1–L5 headline, 2026-12-03 (STATUS row 674)

⚠️ FOR QUOTING, the current figures are the LAST addenda's (ADDENDUM 4, read by the tool at 3c5c158; ADDENDUM 5, every ground
log-confirmed by the tool at c47700e; ADDENDUM 6, the same under the tool at 8e8a7be, which credits a closed theorem: 0 roots):
all 70 rows GROUNDED, 0 UNGROUNDED, 0 OPEN. Every earlier block's figures are its own sha's.

`harness/headline_apps.py` over `harness/HEADLINES-L1L5.tsv`, at two shas: 1cc677e, the sha the 2026-12-03 L1–L5 statement
refuter pass read (its refuter C found ten headlines applied nowhere, by two search methods), and 4ba8e7f, after rows 671–673's
closed witnesses. Every block below is the tool's own output, copied by script.

At 1cc677e the instrument reads exactly the refuter's ten, by name. At 4ba8e7f no headline is without an application; the ten
are applied by the witnesses in their layers' probes/ only (column `wit m1`), which the table says.

**ADDENDUM (row 675, the same day): the blocks below are the tool AS IT WAS at this record's commit, and one figure in them is
superseded.** `L3 R4`'s `lib m1` reads 23 in both blocks; 20 of those 23 lines mention l4/VIRL4/RouterV.lean's own
`inductive R4` (namespace VIRL4), not L3's theorem R4. Row 675's copy rule (a file that declares its own same-named copy is
skipped and listed) reads **3**. No verdict moves (3 ≥ 1). Row 675 also added a GROUND verdict; on this list at 72b2c48 it
reads 0 UNGROUNDED and 11 OPEN (headlines applied only inside helpers the list does not name). The selftest now has 19 arms and
the mutants are eleven; the counts quoted below (9 arms, four copies) are those of the tool at this record's commit.

## The self-test (each arm is a plant the instrument must see)
```
== selftest (each arm is a plant the instrument must SEE)
   PASS A1 a never-used headline reads 0 on both axes
   PASS A2 comments, a nested block and a docstring are not code uses (lib m1 = 2: bar, baz)
   PASS A3 the raw axis sees them (lib m2 = 7: line 4, two in line 5, 6, 7, 8, and the string in 10)
   PASS A4 probes and mutants are counted apart
   PASS A5 a comment-only name reads m1 0, m2 1
   PASS A6 foo₁, foo_bar and a string are not foo
   PASS A8 a recursive call inside its own declaration is not an application (rec reads 1: line 15 only)
   PASS A9 a #closure line reads, never applies
   PASS A7 a stale pin (line 7 is not foo's declaration) is UNREADABLE
   selftest: 9 arms, 0 failed
```

## Red backwards (`--mutants`): four copies of the instrument, each with one shape switched off; each selftest must fail
```
== mutants (each must make the selftest FAIL)
   nostrip: selftest rc=1, FAIL arms ['A2', 'A5', 'A6'] (RED, as required)
   nokind: selftest rc=1, FAIL arms ['A2', 'A3', 'A4'] (RED, as required)
   noblock: selftest rc=1, FAIL arms ['A8'] (RED, as required)
   auditnarrow: selftest rc=1, FAIL arms ['A2', 'A3', 'A9'] (RED, as required)
   mutants: 4, 0 not red
```

## At 1cc677e
```
headline_apps at 1cc677e: 26 headlines (m1 = code lines using the name; m2 = raw occurrences)
layer	name	lib m1	lib m2	wit m1	red m1
L1	progress₁	0	0	0	0
L1	preservation₁	0	0	0	0
L1	safety₁	1	1	0	0
L1	determinism	2	5	0	0
L1	den_typed	1	1	0	0
L1	soundness	1	10	0	0
L1	adequacy	3	3	0	0
L2	frame	1	53	0	0
L2	y5_closed	0	0	0	0
L2	preservation	0	4	0	0
L2	conservative_typing	1	1	0	0
L2	conservative_steps	1	1	0	0
L2	conservative_den	1	1	0	0
L3	R4	23	30	0	1
L3	R5_frame	0	0	0	0
L3	R6	0	2	0	0
L4	frame₄	0	0	0	0
L4	par₄_rule	1	1	0	0
L4	triple₄_adequate	0	1	0	0
L4	ce_fwd	0	0	0	0
L4	ce_bwd	0	0	0	0
L5	pres₅	1	1	0	0
L5	progress₅	1	1	0	0
L5	frame₅	1	2	0	1
L5	ce_fwd	5	8	0	0
L5	ce_bwd	3	6	0	0
VERDICT: no library application: 10 ['L1.progress₁', 'L1.preservation₁', 'L2.y5_closed', 'L2.preservation', 'L3.R5_frame', 'L3.R6', 'L4.frame₄', 'L4.triple₄_adequate', 'L4.ce_fwd', 'L4.ce_bwd']
VERDICT: no application at all (library or probes): 10 ['L1.progress₁', 'L1.preservation₁', 'L2.y5_closed', 'L2.preservation', 'L3.R5_frame', 'L3.R6', 'L4.frame₄', 'L4.triple₄_adequate', 'L4.ce_fwd', 'L4.ce_bwd']
VERDICT: named only in library comments or docstrings: 3 ['L2.preservation', 'L3.R6', 'L4.triple₄_adequate']
LIMITS: text, not elaborated terms (a same-named binder counts; a name never written is not seen); the population is the search directories only; the list is a snapshot.
```

## At 4ba8e7f
```
headline_apps at 4ba8e7f: 26 headlines (m1 = code lines using the name; m2 = raw occurrences)
layer	name	lib m1	lib m2	wit m1	red m1
L1	progress₁	0	0	2	0
L1	preservation₁	0	0	2	1
L1	safety₁	1	1	0	0
L1	determinism	2	5	0	0
L1	den_typed	1	1	1	1
L1	soundness	1	10	0	0
L1	adequacy	3	3	0	0
L2	frame	1	58	0	0
L2	y5_closed	0	0	2	1
L2	preservation	0	4	8	0
L2	conservative_typing	1	1	0	0
L2	conservative_steps	1	1	0	0
L2	conservative_den	1	1	0	0
L3	R4	23	32	2	1
L3	R5_frame	0	0	1	1
L3	R6	0	3	3	0
L4	frame₄	0	0	1	1
L4	par₄_rule	1	1	0	0
L4	triple₄_adequate	0	1	2	0
L4	ce_fwd	0	0	1	0
L4	ce_bwd	0	0	1	0
L5	pres₅	1	1	9	0
L5	progress₅	1	1	3	0
L5	frame₅	1	2	0	1
L5	ce_fwd	5	8	0	0
L5	ce_bwd	3	6	0	0
VERDICT: no library application: 10 ['L1.progress₁', 'L1.preservation₁', 'L2.y5_closed', 'L2.preservation', 'L3.R5_frame', 'L3.R6', 'L4.frame₄', 'L4.triple₄_adequate', 'L4.ce_fwd', 'L4.ce_bwd']
VERDICT: no application at all (library or probes): 0 []
VERDICT: named only in library comments or docstrings: 3 ['L2.preservation', 'L3.R6', 'L4.triple₄_adequate']
LIMITS: text, not elaborated terms (a same-named binder counts; a name never written is not seen); the population is the search directories only; the list is a snapshot.
```

**ADDENDUM 2 (STATUS row 681): the 11 OPEN rows DECIDED by chain closure, at ecbd24d.** `chain_close.py` added the enclosing library
theorem of every undecided application as a chain-closure row (column 5 `e`; 44 rows in 7 passes, 0 unresolved). On
the closed list of 70 rows: GROUNDED 25, UNGROUNDED 45, **OPEN 0**.
- Of the 26 headlines, 8 are UNGROUNDED: `L1.safety₁`, `L1.adequacy`, `L2.conservative_typing`, `L2.conservative_steps`, `L2.conservative_den`, `L5.frame₅`, `L5.ce_fwd`, `L5.ce_bwd`. Each is applied only along chains
  that end at a ROOT nothing closed applies. The other three formerly OPEN rows are GROUNDED through their chains.
- The 8 roots (UNGROUNDED, no library application), by their declaration lines:
  - `L2.M5_triple` (l2/VIRL2/M5.lean:28): `theorem M5_triple (P : Assn) : Triple P M5 (fun v σ => v = ci 55 ∧ P σ) := by`
  - `L1.den_iff_steps` (l1/VIRL1/Adequacy.lean:56): `theorem den_iff_steps {e : Tm S} {v} : v ∈ den e ↔ ∃ a, Steps e (.ret a) ∧ a.eval = some v :=`
  - `L2.M5_typed` (l2/VIRL2/M5.lean:15): `theorem M5_typed : HasType₂ [] [] M5 tint := conservative_typing L1.K5_typed`
  - `L2.M5_meaning` (l2/VIRL2/M5.lean:18): `theorem M5_meaning (σ : Store) : den₂ (M5, σ) = Part.some (ci 55, σ) := by`
  - `L5.R5_frame₅` (l5/VIRL5/Router5.lean:31): `theorem R5_frame₅ {p : Int} {f : Int → Int} (R : Assn) (hs0 : 0 ≤ SvA f p) (hs4 : SvA f p < 4) (ht0 : 0 ≤ TvA `
  - `L5.ce_step` (l5/VIRL5/CE.lean:243): `theorem ce_step (e : Tm₂) (σ : Store) (c' : Config₅) :`
  - `L5.correct₅` (l5/VIRL5/Final5.lean:33): `theorem correct₅ : CorrectStmt₅ := correct₅_ofT refine₅T`
  - `L5.safety₅` (l5/VIRL5/Final5.lean:30): `theorem safety₅ : SafetyStmt₅ := safety₅_ofT refine₅T`
- READ, not a tool verdict: the tool grounds only from a closed PROBE or a library `example`, because a library theorem's header
  can look closed while its type quantifies. Some roots are closed or premise-free facts about concrete programs (no binder, or a
  frame/store binder only); one closed probe application each would ground their chains, as row 680's W6 did. The others are
  generic lemmas that need a concrete instance. STATUS row 684 takes them as witness rows.

**ADDENDUM 3 (STATUS row 684): closed witnesses for the 8 roots, at 9994023.** Each root of ADDENDUM 2 now has a CLOSED
probe application in its layer's probes/ (`L1Wit3`, `L2Wit3`, `L5Wit3`, `L5Wit4`), and each probe file has a red twin in
mutants/. The probes were committed with their prediction before any in-tree build (4f0cb83), and the 8 in-tree logs
match that prediction on every field (9994023).
- The 8 roots, their `wit cl` column at 9994023: `L1.den_iff_steps` 2, `L2.M5_typed` 1, `L2.M5_meaning` 2, `L2.M5_triple` 1, `L5.correct₅` 2, `L5.safety₅` 1, `L5.ce_step` 2, `L5.R5_frame₅` 1. Each is GROUNDED.
- **The 26 headlines: GROUNDED 26, UNGROUNDED 0, OPEN 0** (at ce5eee3:
  GROUNDED 18, UNGROUNDED 8). Newly GROUNDED: `L1.adequacy`, `L1.safety₁`, `L2.conservative_den`, `L2.conservative_steps`, `L2.conservative_typing`, `L5.ce_bwd`, `L5.ce_fwd`, `L5.frame₅`.
- The 44 chain rows: GROUNDED 42, UNGROUNDED 2 (`L3.det_letRet`, `L3.letRet_rule`), OPEN
  0.
  - READ, not a tool verdict AT THIS SHA (since ADDENDUM 4 the tool reads it, GROUNDED): those two are applied by `L3.R4`, which is GROUNDED, through the `pl` macro
    (l3/VIRL3/RouterTriple.lean:61 writes `letRet_rule`; `letRet_rule`'s proof applies `det_letRet`; R4's proof invokes `pl`
    three times, :75–77). A macro's use never writes the name at the use site. The one text use, inside the macro, is
    attributed to `letRet_rule` itself, the nearest declaration above it (`macro` is not in the tool's declaration
    pattern, harness/headline_apps.py:106–107). That is its declared limit ("a use that never writes the name … is not
    seen").
- What a witness shows: every premise of the root's application is proved, and the conclusion is read at a concrete program
  (K5; M5 at two stores and at its run; the stored block and the empty input; M1's first step; F5's run beside a second
  region). A witness grounds the chains above its root; it says nothing about statements the chains do not reach.


**ADDENDUM 4 (STATUS row 690): the macro READ is now a tool verdict, at 3c5c158.** `harness/headline_apps.py` follows one-token
`macro "tok"` bodies (arm A21, red first; mutant `nomacro`): a use inside one is credited to each declaration that invokes
tok. The old tool and the new one read the same sha (c600eaf); exactly 2 rows moved, each UNGROUNDED → GROUNDED,
and no other column of any row changed: `L3.det_letRet`, `L3.letRet_rule`.
- All 70 rows: GROUNDED / UNGROUNDED / OPEN 70 / 0 / 0 (old tool at c600eaf: 68 / 2 / 0).
- The 26 headline (non-chain) rows: 26 / 0 / 0 (old tool: 26 / 0 / 0).
- UNGROUNDED left (0): none.
- LIMIT (the tool's, printed with its table): `macro_rules`, `syntax`, `elab` and `notation` bodies are not followed, and an
  ordinary identifier spelled like a macro token reads as an invocation.

**ADDENDUM 5 (STATUS row 693): every GROUNDED row is now LOG-CONFIRMED, read at 9c84f45 by the tool at c47700e.** `harness/headline_apps.py` now grounds a probe application only when the probe's code writes no `sorry` and a
committed build log of that exact blob (logged-build.sh's header `file=` and `file_sha256=`) reads `saltbuild EXIT=0`
without sorryAx; otherwise the row is GROUNDED-UNLOGGED (arms A22–A25, red first; mutants `nologcheck`, `nosorry`).
- This list: 54 closed probe applications, 54 of them log-confirmed; rows with an unlogged one: 0. GROUNDED-UNLOGGED
  rows at the tip: 0. No verdict moved.

**ADDENDUM 6 (STATUS row 781): a closed library theorem is its own witness (GROUNDED-CLOSED), read at 79d685e by the tool at 8e8a7be.** `harness/headline_apps.py` now credits a list theorem in a library file whose WRITTEN statement carries no
premise (no binder but index groups; no `∀`, `Π`, `forall`, `→`, `->`, `let` or `have` before its `:=`; no `variable`
above it; no `sorry` or `admit` in its block) as its own witness. The label names ROOTS only: a closed theorem that a
grounded list theorem, a probe or an example applies reads GROUNDED (arms A26–A33, written with the shape, so red
backwards: each fails under its mutant, eight mutants).
Definitions are not unfolded (a named Prop or a triple can hide a premise), the probe rule's limit too; the report
prints each root's written statement on a ROOT line.
- This list, the tool before (the blob at 79d685e) and after, both at 79d685e: rows moved 0.
- Read closed by the text: 5; roots (GROUNDED-CLOSED): 0; every closed row that is not a root is grounded by an application too (a probe, an example or a grounded list theorem). The closed rows' written statements, copied by script:
  - `L2.M5_typed`: `HasType₂ [] [] M5 tint`
  - `L4.N1_S`: `Triple₄ I₁ (fun _ σ => σ = Store.empty) N1 (fun v _ _ => ∃ w, v = c4 w)`
  - `L5.refine₅T`: `Refine₅T`
  - `L5.correct₅`: `CorrectStmt₅`
  - `L5.safety₅`: `SafetyStmt₅`
- No verdict moved: all 70 rows GROUNDED 70, UNGROUNDED 0, OPEN 0, GROUNDED-UNLOGGED 0, GROUNDED-CLOSED 0.

**ADDENDUM 7 (STATUS row 952): a non-author read of this record (O88, row 508 part 1: 0 HIGH, 0 MED, 2 LOW, 1 NOTE), each finding
taken; no figure, verdict or order in this file moves.** The fixes are row 951's commits c269de41 and c1bc01b5.
- LOW 1, ADDENDUM 4's LIMIT line ("the tool's, printed with its table"): at every sha before c269de41 this was half true. The
  LIMITS line the tool printed carried the under-crediting clause only (other macro forms are not followed). The over-crediting
  clause, that an ordinary identifier spelled like a macro token reads as an invocation, was in the module docstring alone, so
  read the parenthetical there as "the tool's docstring". From c269de41 the printed LIMITS line carries both clauses, and arm
  A67 asks for both (red first: 67 arms, 1 failed, then 0 failed; the mutant `nooverlimit` restores the old string and reds A67
  alone). The over-crediting direction credited nothing in this list: the read counts the token `pl` at 2830435 (the public
  twin of c600eaf) on 7 code lines in the list's search directories (l1 to l5; all 7 are in l3/), which are the macro's own
  line, R4's three invocations and a mutant's three. The tree's 6 other `.lean` lines with the word are outside those
  directories: a docstring in k7/K7, two invocations in k7/probes, and a binder named `pl` on three lines in s3/probes.
- LOW 2, ADDENDUM 2's `chain_close.py`: the script that this addendum, the list's header, compiler/HEADLINE-APPS-RESULTS and the
  headers of four probes (L1Wit3, L2Wit3, L5Wit3, L5Wit4) name was in no commit until c1bc01b5. It had run from run-box scratch.
  It is committed there, unedited, as `harness/chain_close.py` (sha256/16 c71fe68b18769f1b), and this list's run is beside it
  as `harness/chain-close-row681.out` (7 passes, ADDED 44, UNRESOLVED 0). Re-run with the tool as it ran (a checkout of
  694cab6d, the public twin of ecbd24d, as its root, and the list as it stood there), its stdout is byte-equal to that file, and
  its 44 added rows equal this list's 44 `e` rows.
- NOTE 1, ADDENDUM 2's `L5.R5_frame₅` line: it is the first 110 of the declaration line's 114 characters, cut without a mark.
  The whole line, at 694cab6d's l5/VIRL5/Router5.lean line 31, ends `(ht0 : 0 ≤ TvA f p)`. The other seven roots' lines are
  whole.
