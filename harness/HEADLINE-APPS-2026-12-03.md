# HEADLINE-APPS — applications per L1–L5 headline, 2026-12-03 (STATUS row 674)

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
