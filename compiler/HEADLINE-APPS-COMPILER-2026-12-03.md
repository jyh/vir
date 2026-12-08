# Applications per published COMPILER theorem — the zero-check, 2026-12-03 (STATUS row 675)

**What this is.** Row 674's instrument (`harness/headline_apps.py`) run over the Lean arm's published compiler theorems, so
that a theorem nothing applies is VISIBLE without a refuter pass. The list is `compiler/HEADLINES-COMPILER.tsv` (54 rows; its
header says how each row was derived). It lives here, in a Lean-arm directory, never in the shared `harness/`. The table below
is read from git objects at **72b2c48** (the tip of the local branch row671, which carries row 657's restatements); the
`.lean` files are unchanged at the commit that adds this file.

**The answer.** Of 54 theorems, **29 are GROUNDED** (a closed probe applies them, directly or through a chain of listed
theorems). **25 have no closed instance:**
- **the ten E-C2 driver theorems** (UNGROUNDED, as they must be: their premises are jointly false, s3/probes/LoopNotInLower3.lean),
  each restated in containment form, and **every restatement is GROUNDED**;
- **fifteen others, none known to be vacuous, each without a witness**: 11 UNGROUNDED by the tool and 4 OPEN that a hand-read
  closes (below). They are taken as **seven witness rows**, one per family, because one closed instance grounds a family.

## The instrument, and what row 675 changed in it

Row 674's tool counted applications per theorem. Run on the compiler arm, that count passed six of the ten vacuous driver
theorems: each reads `lib m1 = 1`, and each one application sits inside the proof of another member, so the chain ended at a
theorem nothing applies. That is how the family stayed unnoticed for 18 days. Row 675 adds the shapes this population
showed, each red first and each with a mutant that switches it off:

| shape | arm | went red on the unedited tool | mutant (kills) |
|---|---|---|---|
| `attempts/` files are red controls, not library | A10 | A10 FAIL | noattempts (A10) |
| GROUND: a chain of library applications ending at an unapplied theorem is UNGROUNDED at every link | A11 | A11 FAIL (naive grounding) | nochain (A11 A13 A14 A17) |
| a probe applies it: GROUNDED through the chain | A12 | passes on both | — |
| an application inside a declaration not on the list is OPEN | A13 | A13 FAIL (naive grounding) | nochain |
| OPEN passes through an OPEN list theorem | A14 | — | noopen (A14) |
| `probes/Mut*.lean` (red controls) and `probes/Ctl*.lean` (their unmutated twins) are not witnesses | A15 | A15 FAIL | nomutprobe (A15) |
| a file that declares its own same-named copy is skipped and listed, with its qualified-mention count | A16 | A16 FAIL | nocopy (A16) |
| a probe theorem with a hypothesis binder is no closed instance (OPEN); one over `(k : Nat)` only is | A17, A18 | A17 FAIL | noclosed (A17) |
| a list row may carry a fifth (source) column; six columns are refused | A19 | A19 FAIL | nocols (A19) |

`--selftest`: 19 arms, 0 failed. `--mutants`: 11, each red. `harness/selftest.sh`: SELFTEST rc=0 (ARM77 reaches both).

**Effect on the L1–L5 list** (`harness/HEADLINES-L1L5.tsv`, at 72b2c48): every column is unchanged except **L3.R4's `lib m1`,
23 → 3**. The copy rule found that l4/VIRL4/RouterV.lean declares its own `inductive R4` in namespace VIRL4, and 20 of the 23
hits were mentions of that inductive (0 qualified mentions). No verdict moves (3 ≥ 1). The new verdicts on that list read
**0 UNGROUNDED, 11 OPEN**: eleven L1–L5 headlines are applied only inside helpers the list does not name, so this list cannot
decide them (queued as its own row).

**The plant.** A copy of the compiler list with one pin moved one line (`lift3`, Cross3.lean:15 → 16) exits **2**:
`UNREADABLE: s3 lift3: s3/S3/Cross3.lean:16 is not its declaration at 72b2c48`.

## The table at 72b2c48

Columns: `lib m1` library code lines using the name (own declaration and `#`-commands excluded); `lib m2` raw occurrences;
`wit m1` probe lines; `wit cl` probe lines inside a CLOSED declaration (no binder but an index `(k : Nat)`); `red m1` reds,
controls and attempts; `ground` the verdict.

```
layer	name	lib m1	lib m2	wit m1	wit cl	red m1	ground
compiler	compile_refines	10	20	7	7	4	GROUNDED
compiler	compile_refines_mem	7	9	0	0	6	GROUNDED
compiler	compile_noovf	14	24	3	0	10	GROUNDED
compiler	s1_refines	0	1	7	7	0	GROUNDED
compiler	s2_init	27	28	10	7	14	GROUNDED
compiler	s2_refines	2	6	7	7	0	GROUNDED
s3	compile_x86_provedS	1	4	0	0	0	OPEN
s3	lift3	3	7	0	0	2	GROUNDED
s3	compile_x86	1	17	7	7	0	GROUNDED
s3	drv_iter	1	6	0	0	0	UNGROUNDED
s3	driver_x86	0	5	0	0	0	UNGROUNDED
s3	drv_iter_N	1	9	0	0	0	UNGROUNDED
s3	drv_iterS	1	6	5	5	0	GROUNDED
s3	driver_x86S	0	6	2	2	0	GROUNDED
s3	drv_iter_RS	1	5	3	3	0	GROUNDED
s3	driver_x86_RS	0	4	3	3	0	GROUNDED
s3	drv_iter_NS	0	4	3	3	0	GROUNDED
s3	compile_x86S	1	3	0	0	0	OPEN
s3	compile_entry	1	4	0	0	0	OPEN
s3	compile_entry_run	1	4	1	0	0	OPEN
s3	compile_x86_noarith	0	2	0	0	0	UNGROUNDED
s3	compile_x86_proved	1	5	0	0	0	UNGROUNDED
s3	resWhy_false	5	12	25	22	3	GROUNDED
s3	s3_refines_from_s2	10	25	10	7	3	GROUNDED
s3	drv_iter_R	1	6	0	0	0	UNGROUNDED
s3	driver_x86_R	1	7	0	0	1	UNGROUNDED
s3	compile_x86_tied	1	6	2	2	0	GROUNDED
s3	compile_x86_noovf	0	3	1	1	0	GROUNDED
s3	lift3S	1	2	0	0	0	GROUNDED
s3	compile_x86_tiedS	1	2	1	1	0	GROUNDED
s3	compile_x86_noovfS	0	1	1	1	0	GROUNDED
s3	drv_iter_tiedS	1	3	1	1	1	GROUNDED
k5	deflate_noovf_loaded	6	6	0	0	5	GROUNDED
k5	deflate_noovf	2	5	0	0	1	GROUNDED
k7	deflate_x86	0	3	0	0	0	UNGROUNDED
k7	deflate_x86_N	0	3	0	0	0	UNGROUNDED
k7	drv_iter_D	1	5	0	0	0	UNGROUNDED
k7	drv_iter_DS	1	2	1	1	1	GROUNDED
k7	router_driverS	1	2	1	1	1	GROUNDED
k7	router_served_x86S	0	1	1	1	1	GROUNDED
k7	deflate_x86S	0	1	1	1	1	GROUNDED
k7	deflate_x86_NS	0	1	1	1	1	GROUNDED
k7	router_inR	4	9	4	1	2	GROUNDED
k7	exit_code_all	0	1	0	0	0	UNGROUNDED
k7	router_driver	1	4	0	0	0	UNGROUNDED
k7	router_served_x86	0	3	0	0	0	UNGROUNDED
k7	router_entry	0	1	0	0	0	UNGROUNDED
k7	router_triple_x86_proved_p	0	1	0	0	0	UNGROUNDED
k7	router_R4_x86	0	1	0	0	0	UNGROUNDED
k7	router_triple_x86_p	1	5	0	0	0	UNGROUNDED
k7	router_triple_x86	0	1	0	0	0	UNGROUNDED
k7	router_x86	1	3	0	0	2	UNGROUNDED
deflate	safety_bytes	0	0	0	0	0	UNGROUNDED
deflate	correct_bytes	0	0	0	0	0	UNGROUNDED
```

The tool's verdict lines: no library application 21 · no application at all 12 · named only in library comments or
docstrings 19 · **UNGROUNDED 21 · OPEN 4** · SKIPPED copy files on 20 rows. Of the skipped files, 19 entries are reds (16
qualified mentions, none of which can ground) and 4 are probes that declare their own `router_entry` or `router_R4_x86` (0
qualified mentions): nothing that could ground is hidden.

## Reading the zeros

**1. The E-C2 ten, UNGROUNDED 10 of 10:** `drv_iter`, `driver_x86`, `drv_iter_N`, `drv_iter_R`, `driver_x86_R`, `deflate_x86`,
`deflate_x86_N`, `drv_iter_D`, `router_driver`, `router_served_x86`. No witness can exist. Their restatements read GROUNDED:
`drv_iterS`, `driver_x86S`, `drv_iter_RS`, `driver_x86_RS`, `drv_iter_NS`, `drv_iter_DS`, `router_driverS`,
`router_served_x86S`, `deflate_x86S`, `deflate_x86_NS`. **A known population, read 10 of 10 by the instrument;** six of them
read `lib m1 = 1`, so a count alone would have passed them.

**2. The four OPEN, closed by hand:** `compile_x86S`, `compile_entry`, `compile_entry_run`, `compile_x86_provedS`. Their one
chain to a probe runs through k7/probes/RouterEntryCapBool.lean's own `router_entry`, a probe theorem with premises (`hreg`,
`hw`, `hpl`, …). That file's first line says its `router_entry` fails at the decider's typing, and RESULTS-16:60 says the
file no longer builds against the tip. Their library chains end at `K7.router_entry` (UNGROUNDED). **No closed instance.**

**3. The witness rows taken (STATUS), one closed instance per family:**

| family | theorems it grounds | why one is enough |
|---|---|---|
| W1 | `compile_x86_noarith` | applied nowhere |
| W2 | `router_triple_x86_proved_p`, `compile_x86_proved` | the second's one library application is inside the first |
| W3 | `router_triple_x86`, `router_triple_x86_p`, `router_x86` | each is applied inside the one before it |
| W4 | `exit_code_all` | applied nowhere |
| W5 | `router_R4_x86` | applied nowhere (three probes declare their own copy) |
| W6 | `safety_bytes`, `correct_bytes` | applied nowhere (0 raw occurrences outside the audit) |
| W7 | `router_entry`, and through it `compile_entry_run`, `compile_entry`, `compile_x86_provedS`, `compile_x86S` | the chain above |

A witness is a closed declaration in the family's probes/ with every premise discharged, built through `saltbuild.sh` and
judged by its EXIT line, with a red control; WRONG-IF a family has no inhabitant (then it is a vacuity finding, posted at once).

## Limits (the tool prints its own beside the table)
- Text, not elaborated terms: a same-named binder counts as a use; a use that never writes the name is not seen.
- A probe counts as closed by its header's binders, read from text; whether it elaborated without `sorry` is its build log's
  to say, not this tool's.
- GROUND is relative to the list: a chain through a declaration the list does not name is OPEN, never GROUNDED.
- The population is the list: 60 further library theorems that RESULTS-12..18 name are not on it (measured at 72b2c48).

## Reproduce
```
python3 -I harness/headline_apps.py --selftest
python3 -I harness/headline_apps.py --mutants
python3 -I harness/headline_apps.py --sha 72b2c48 --list compiler/HEADLINES-COMPILER.tsv
```

## ADDENDUM 1 (STATUS row 680): the witnesses, and the table re-run at db4e735
Six of the seven families are witnessed in tree, each built as predicted in a commit before its build, each with a red
(s3/probes/NoArithWit.lean; k7/probes/RouterWit.lean and RouterWitP.lean; deflate/probes/BytesWit.lean; their logs row680-*).
Re-run: `python3 -I harness/headline_apps.py --sha db4e735 --list compiler/HEADLINES-COMPILER.tsv` reads **39 of 54 GROUNDED**
(29 at 72b2c48). Moved to GROUNDED (10): `compile_x86_noarith`, `compile_x86_proved`, `exit_code_all`, `router_triple_x86_proved_p`, `router_R4_x86`, `router_triple_x86_p`, `router_triple_x86`, `router_x86`, `safety_bytes`, `correct_bytes`.
- VERDICT: UNGROUNDED (no chain of applications, through this list, reaches a probe or an example): 11 ['s3.drv_iter', 's3.driver_x86', 's3.drv_iter_N', 's3.drv_iter_R', 's3.driver_x86_R', 'k7.deflate_x86', 'k7.deflate_x86_N', 'k7.drv_iter_D', 'k7.router_driver', 'k7.router_served_x86', 'k7.router_entry']
- VERDICT: OPEN (a chain leaves this list, so the list cannot decide it): 4 ['s3.compile_x86_provedS', 's3.compile_x86S', 's3.compile_entry', 's3.compile_entry_run']
What is left is family W7 alone: `router_entry` and, through its one chain, the four OPEN rows. The E-C2 ten stay UNGROUNDED, as
they must. W2 needed a direct application (`wW2d`): the first witness applied `router_triple_x86_proved_p` only inside row 528's
`router_x86_run`, a probe theorem with premises, which the tool rightly reads as OPEN.

## ADDENDUM 2 (STATUS row 680, closed): the seventh family, and the table at af700d9
W7 is witnessed in tree: k7/probes/RouterEntryWit.lean (`wW7`, K7.router_entry at one closed program of four blocks, from the
zero world's loader image at the loop head), with its red k7/attempts/RouterEntryWitRed.lean (the loop calls F before the
decider: router_entry refuses it, 1 error). Logs row680-entrywit-001 and row680-entrywitred-001.
Re-run at af700d9: **44 of 54 GROUNDED**. Moved (5): `compile_x86_provedS`, `compile_x86S`, `compile_entry`, `compile_entry_run`, `router_entry`.
- VERDICT: UNGROUNDED (no chain of applications, through this list, reaches a probe or an example): 10 ['s3.drv_iter', 's3.driver_x86', 's3.drv_iter_N', 's3.drv_iter_R', 's3.driver_x86_R', 'k7.deflate_x86', 'k7.deflate_x86_N', 'k7.drv_iter_D', 'k7.router_driver', 'k7.router_served_x86']
- VERDICT: OPEN (a chain leaves this list, so the list cannot decide it): 0 []
**Every published compiler theorem on this list now has a closed instance except the ten E-C2 originals**, whose premises are
jointly false and which are restated, each restatement GROUNDED. Row 680 is closed.
A prediction miss, disclosed in the logs commit: W7's prediction counted 8 axiom lines that its scratch build printed while
replaying an import; the in-tree builds did not replay it. The file's own lines matched exactly.

## ADDENDUM 3 (STATUS row 693): every GROUNDED row is now LOG-CONFIRMED, read at 9c84f45 by the tool at c47700e `harness/headline_apps.py` now grounds a probe application only when the probe's code writes no `sorry` and a
committed build log of that exact blob (logged-build.sh's header `file=` and `file_sha256=`) reads `saltbuild EXIT=0`
without sorryAx; otherwise the row is GROUNDED-UNLOGGED (arms A22–A25, red first; mutants `nologcheck`, `nosorry`).
- This list: 111 closed probe applications, 111 of them log-confirmed; rows with an unlogged one: 0. GROUNDED-UNLOGGED
  rows at the tip: 0. No verdict moved.

## ADDENDUM 4 (STATUS row 702): the table at 4e97945, a catch-up (no verdict moved)
The RESULTS record's ADDENDA 9 and 11 (rows 695 and 697) added probes that copy row 680's zero-world block, whose generic run
theorem names one row of THIS list; this record had not said so.
- Witness-line counts that moved, 9c84f45 → 4e97945 (1): `k7.router_triple_x86_proved_p` (5 → 7), by the copied block, once in
  each of the two new router probes; neither applies it at a closed instance.
- This list: 111 closed probe applications, all 111 log-confirmed at 4e97945 (as at 9c84f45).
- No verdict moved: all 54 rows GROUNDED 44, UNGROUNDED 10, OPEN 0, as at 9c84f45.

## ADDENDUM 5 (STATUS row 781): a closed library theorem is its own witness (GROUNDED-CLOSED), read at 79d685e by the tool at 8e8a7be. `harness/headline_apps.py` now credits a list theorem in a library file whose WRITTEN statement carries no
premise (no binder but index groups; no `∀`, `Π`, `forall`, `→`, `->`, `let` or `have` before its `:=`; no `variable`
above it; no `sorry` or `admit` in its block) as its own witness. The label names ROOTS only: a closed theorem that a
grounded list theorem, a probe or an example applies reads GROUNDED (arms A26–A33, written with the shape, so red
backwards: each fails under its mutant, eight mutants).
Definitions are not unfolded (a named Prop or a triple can hide a premise), the probe rule's limit too; the report
prints each root's written statement on a ROOT line.
- This list, the tool before (the blob at 79d685e) and after, both at 79d685e: rows moved 0.
- Read closed by the text: 0; roots (GROUNDED-CLOSED): 0.
- No verdict moved: all 54 rows GROUNDED 44, UNGROUNDED 10, OPEN 0, GROUNDED-UNLOGGED 0, GROUNDED-CLOSED 0.

## ADDENDUM 6 (STATUS row 952): a non-author read of this record (O88, row 508 part 2: 0 HIGH, 0 MED, 0 LOW, 2 NOTES), both taken; no figure or verdict moves
- NOTE 1, ADDENDUM 4's "Witness-line counts that moved": the same row's `red m1` moved too, 3 → 5. Each of the two new router
  probes has a red twin in k7/attempts that copies the same block, one line each. Read the line as "(and `red m1` 3 → 5, by
  the two new reds)". A red never grounds a row. Re-read for this addendum by `harness/headline_apps.py` as at c269de41, over
  the public twins of 9c84f45 and 4e97945 (52cc9a49 and 03196875): exactly one row differs, `k7.router_triple_x86_proved_p`,
  with `wit m1` 5 → 7 and `red m1` 3 → 5.
- NOTE 2, the limits line's "60 further library theorems that RESULTS-12..18 name": five of the 60 (`closed`, `letE`, `push`,
  `reject`, `store`) are the WORD tokens that compiler/HEADLINE-APPS-RESULTS-2026-12-03.md (row 682) reads as the RESULTS
  sentence using the token for something else. Read it as "60 (55 after row 682's WORD reading)". The 55 are that record's
  `f` rows.
