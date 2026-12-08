# RESULTS-18 — the fixed-width modular layer, Lean arm, scored at its close (OBJECT-MODINT, PREDICTIONS-amend-29 MI1–MI7)

Scored 2026-11-30 by the 112th vir head at master **bba9714** (#115's merge; its tree equals the scanned head 1f97c13). The
pre-layer sha is **859bce8** (ERRATA-MODINT E1). amend-29's scoring rule: "at the layer's close (K-M1 and K-M2 green, with the
axiom receipt), or at its checkpoint, whichever comes first". Both were reached by the 111th head. K-M2's receipt is ml-064 with
ml-audit-022, and h111 is the 6th head with a layer log.

The writer is also the builder. Every instrument was declared in compiler/DECLARATIONS-S3.md **Addendum 32** (7fd5f16) before
any count was read by it, and that addendum names what this head already knew. Every figure below is printed by
`harness/mi_counts.py` (a59df7f) from git objects, or read from the one control log this head added. **A non-author read is
OWED.** It is asked for on the bus with this file. Until it lands, this page reports what was measured, not a read.

## The object scored
The layer extends L2 and the compiler in place. OBJECT-MODINT (ad38799), ERRATA-MODINT E1–E2 (9582354), and the stage records:
- **M1–M3 at L2** (l2/, cec2727): `Op.m q` carries every layer operator (E2). P is unchanged, so `Sig.Lawful` builds unedited
  (M1). M2 adds typing, preservation and progress cases. M3 is `rt_triple_noM` (l2/VIRL2/ModIntM3.lean).
- **S1 and S2** (compiler/, 99b3df8 onward): the word lowering of `Op.m` (`WCode.mop`); STAGE-S2.
- **S3** (s3/): 10 of 10 constructor classes and 13 of 13 `chk` operators accepted (STAGE-S3, its SUMMARY section).
- **K-M1**: S1, S2 and S3 each stay one ∀-program theorem over the extended source.
- **K-M2**: `S3.compile_x86_noarith` (s3/S3/NoArith.lean, 300d56d).
- **E1's re-pins**: six downstream projects re-pinned to 859bce8 and built once each (343a54b).

## Scores
| id | prediction | measured | verdict |
|---|---|---|---|
| MI1 | 95–240 layer builds | **63** ml-NNN logs with a `saltbuild EXIT=` line at bba9714: l2 **6** (1 green, 5 red) · compiler **9** (4, 5) · bridge **0** · s3 **48** (30, 18). `ml-060` (s3) has no EXIT line and is not a build. No ml-NNN log lies outside the four projects. Coverage: 136 ml- logs at bba9714, 0 at 859bce8, and all 136 have an adding commit in range. Beside the count: 22 audits and 22 audit controls (bridge, compiler, l2, s3), 22 mutant runs (compiler, s3), and 6 pins (deflate, k5, k7, l3, l4, l5; all EXIT=0). | **FALSIFIED (low).** 63 < 95. |
| MI2 | 3–6 vir heads | 23 non-merge commits in 859bce8..bba9714 add an ml- log. Their tags are h106–h111: **6** distinct, for ml-NNN logs and for any ml- log alike. 0 adding commits are untagged. | **HOLDS**, at the upper bound. This head adds no ml- log; its control is `bvc-001`. |
| MI3 | S3 takes the most builds of the four parts | By project: layer **6** · S1+S2 **9** · S3 **48**. The six logs ml-007 to ml-012 were all added by 99b3df8, which touches `.lean` files in compiler/ and s3/. Read either way, the parts are: layer 6 · S1+S2 **5 to 11** · S3 **46 to 52**. | **HOLDS.** S3's least (46) exceeds every other part's most (11). |
| MI4 | no scored root's statement TEXT is edited | 664 `theorem`/`lemma` declarations in l2/, compiler/, bridge/ and s3/ at 859bce8 (81 files; 88 at bba9714). **663 SAME, 1 DIFFER**, 0 missing. The one is **`VIRL2.progress_rt`** (l2/VIRL2/Progress.lean). It is an audit root: all 345 `#print axioms` names in the four Audit.lean files at 859bce8 match a declaration. Its conclusion gained `∨ ArithFault (e, σ)`. | **FALSIFIED** on Addendum 32's audit-root population, the cell of record. The edit is the one OBJECT-MODINT §4 M2 prescribes (finding 1). On count.py's own roots the text census reads 0 changed (HOLDS in text; Addendum 1, branch B). |
| MI5 | K-M2 closes in ≤ 20 builds | MI1's builds added by commits in 6217def^..bba9714: **4** (ml-061, ml-062, ml-063, ml-064). Beside them, the 6 ml-pin builds in the same range. | **HOLDS** (10 even with the pins counted). |
| MI6 | S3 emits no 8-, 16- or 32-bit form for the layer's operators | Census of s3/S3/Lower3.lean at bba9714. Sizes come from x86lean's `Op` at s3's pin 6f85116: each constructor's `Size` argument, and for `setcc` and `cqo` the width their semantics write. `mopCode`'s reach is 22 definitions, 47 form occurrences and 20 distinct (form, size) pairs. Every form reads 64-bit (`q`) or is a branch, except **one `setcc` (8-bit destination)**, in `mopCode`'s `cmp` arm. Excluding setcc, there is no narrow form. `mopPre`'s whole reach and the whole emitter read the same: setcc is their only narrow form. | **FALSIFIED.** Addendum 32 counted setcc as an 8-bit form before the census ran. Every narrow VALUE is re-normalised in a 64-bit register (finding 3). |
| MI7 | ≥ 1 layer bit-vector fact closes by `bv_decide` only through its SAT path | `s3/logs/bvc-001.log`: saltbuild EXIT=0, with 16 axiom prints. Of 12 of ModRep's hand-proved facts at fixed widths, **5 read SAT** (a `_native.bv_decide` axiom: `zxW_eq` at 8, 16 and 32; `zx_add` and `zx_not` at 32). **7 read NOT CLOSED** (`sorryAx`: `sxW_eq` at 8, 16 and 32; `zx_sub` and `zx_neg` at 32; `sx_setWidth` at 32; `sdiv_guard_zero`). **0 read NORMALISER.** The normaliser control `a + b - b = a` reads within the three. | **HOLDS.** The INFORMED expectation missed: `sxW_eq` at 32 reads NOT CLOSED, not SAT (finding 5). |

**Four HOLD (MI2, MI3, MI5, MI7) and three are FALSIFIED (MI1 low, MI4, MI6).** MI4 is FALSIFIED on Addendum 32's audit roots and HOLDS in text on count.py's roots (Addendum 1).

## How each figure was read
- `python3 -I harness/mi_counts.py all` (defaults: base 859bce8, head bba9714, K-M2 from 6217def), rc 0. Its output is committed
  as `harness/mi-counts.txt`, and `harness/reproduce.sh` re-derives it.
- `python3 -I harness/mi_counts.py mi7 s3/logs/bvc-001.log`, rc 0. Its output is in the same file.
- `python3 -I harness/mi_counts.py --selftest`: 18 arms, 0 failed. Each arm is a plant that the instrument must see: a statement
  edit just before `:=` reads DIFFER, a proof-body edit reads SAME, a 32-bit form planted in the reach is counted and one outside
  it is not, setcc reads 8-bit from its semantics, and a multi-line axiom list with a native axiom reads SAT.
  - Going red backwards, two mutants of the instrument were run. With the statement comparison forced to SAME, 4 arms failed.
    With the `Op` context filter removed, 1 arm failed.
- **The control `bvc-001`:** `SALTBUILD=… PRIO=P1 bash s3/logged-build.sh bvc-001 probes/BvControl.lean`.
  - Its header reads `mode=audit … file_sha256=11a532eda7d07018 … src=4ae26b2739c890bb`. That is ml-063's and ml-064's source
    hash, so the scored sources are the ones K-M2 was built on.
  - Ticket P1. Its EXIT line is `saltbuild EXIT=0`.
  - An earlier attempt was refused by the wrapper before any log existed (exit 4: no saltbuild path in a worktree). Nothing ran.
  - Each fact is closed by `first | bv_decide | sorry`, after an `rfl` tie that unfolds ModRep's definition at the literal
    width. A tie carries no sorry, so a failed tie would have been a build error. None failed.

## The findings
1. **MI4 was falsified by the object it predicted about.**
   - OBJECT-MODINT §4 M2 says that progress "names its fault classes: an INDEX fault (as now) or an ARITHMETIC fault". In this
     tree, progress is `progress_rt`, and naming a new class adds a disjunct to its conclusion.
   - MI4 (written blind, at the same commit ad38799) says the extension "only adds constructors, cases and new theorems". The
     two cannot both hold, and the object was the one executed.
   - The 106th head recorded the edit as it made it (cec2727: "progress_rt now names ArithFault … and Y5's TripleIF admits it.
     Both are edits to statement TEXT, and they are recorded for MI4").
   - Beside the census, read by hand (`git diff 859bce8 bba9714 -- l2/VIRL2/Y5.lean`): `TripleIF`, a definition and so outside
     MI4's text census, gained `∧ ¬ ArithFault c` in its fault clause. `y5_closed` and `y5_open`, count.py's L2.Y5 roots, keep
     their text, and their meaning widens through `TripleIF`.
2. **M3 was built as a restatement, not as statement identity.**
   - OBJECT-MODINT §4 M3 says that every scored L2 theorem keeps its statement for the programs it covered, "checked by statement
     identity against the pre-layer sha, not by a reading".
   - MI4's census is that identity check. It reads 663 of 664 identical, and `progress_rt` differs.
   - What was built is `rt_triple_noM`, a new theorem: for a runtime-typed program with no layer operator, every reachable fault is
     an INDEX fault. That is Y5's pre-layer fault clause, restated with `Tm.noM e = true` as a premise. It is proved from the
     extended `rt_triple`.
   - So M3 holds as a restatement for programs with no layer operator. As worded (identity), it fails at `progress_rt` and at
     `TripleIF`. No earlier verdict moves: RESULTS-7's L2 rows stay readable at their own shas.
3. **Addendum 17's narrow-form record was wrong, and the census corrects it.**
   - Addendum 17 lists `setcc r8` among forms headed "all 64-bit", and it declares §5's per-operator record of narrow forms EMPTY.
   - The record is not empty. `cmp` (eq, ult, ule, slt and sle, at every width) emits `setcc cc dl`, which writes an 8-bit
     destination, after `movi rdx 0`.
   - x86lean's `Op.setcc` carries no size: its semantics write `.b`, and x86 has no 64-bit setcc. The form predates the layer,
     since S3's int comparisons (`arithCode`) use it.
   - The answer is a `bool`, so the 64-bit word holds 0 or 1. No narrow ALU, move, shift or division form is emitted.
   - 17a's register limit already covers `setcc` into dl: the roster tests setcc into al only.
4. **The price was high.**
   - MI1 reads 63 against 95–240. By part, against amend-29's price: layer 6 (priced 20–50) · S1+S2 5 to 11 (S2 priced 15–40) ·
     S3 46 to 52 (priced 60–150).
   - MI2's 6 heads sit at the bound, so the work took the heads it was priced at but fewer builds per head than the analogy with
     the Lean compiler's own record (S1 9, S2 41, S3 137) implied.
5. **`bv_decide` closes none of the twelve by its normaliser.**
   - At this toolchain (v4.32.0-rc1), 5 of the 12 instances close only through the SAT path, under a native axiom outside the build
     law's three, and 7 do not close at all.
   - So, under the build law, every one of the twelve had to be proved by hand, as the layer did.
   - The spike's `sext_by_shifts` closed by SAT on a zero-extended 32-bit operand, but `sxW_eq` on an arbitrary 64-bit word does
     not close. Why the 7 failed is not read, because `first | … | sorry` discards `bv_decide`'s message.
6. **A correction to STAGE-S3's SUMMARY (h111, 68492c9).**
   - It read "S3 reads 42–44 and compiler/ (S1 + S2) 9–11", and it named only ml-011 and ml-012 as ambiguous.
   - The instrument finds that ml-007 to ml-010 (compiler/logs) were added by the same commit, 99b3df8, which touches s3's Lean
     too. At bba9714 the ranges are S1+S2 5 to 11 and S3 46 to 52.
   - MI3's verdict is the same under both readings. A dated note is appended to STAGE-S3, and the summary text above it is not
     edited.
7. **`reproduce.sh` read rc 1 at master from #115's merge, on one file, and is repaired here.**
   - `harness/reproduce.sh`, run before any count above was quoted, read `DIFF l4/out/counts-l4.tsv` (rc 1). For example,
     `L4.Q3.frame.withDefs.C5tok` re-derived as 4957 over 91 blocks, while 3749 over 69 is committed.
   - The cause: `count.py --arm l4` follows names into the lower layers' sources, and it was run on the working tree. The layer
     extended l2 in place, while l3's and l4's Lean sources did not change (their diff 859bce8..bba9714 is E1's re-pins only).
   - Measured on archives (l1–l4): at 859bce8 the arm reproduces the committed file SAME, and at bba9714 it reads DIFF.
   - ERRATA-MODINT E1 pinned the six downstream BUILDS, but not this harness read. The committed scored file never moved; its
     re-derivation did.
   - Repair: the l4 check now reads l1–l4 archived at l4's counts commit (0b8b354), as the l3 check already does. reproduce.sh
     then reads **rc 0, 34 files**, with `harness/mi-counts.txt` SAME and the MI selftest at 18 arms, 0 failed.

## What this does NOT claim
- No verdict on any earlier RESULTS row. Every pre-layer count stays readable at its own sha.
- MI4 reads statement TEXT. A definition's edit (`TripleIF`) is read by hand, beside the census, and is not counted by it.
- MI6 reads the forms Lower3 writes. It does not re-run x86lean's differential test. 17a's answer, that all 39 forms are
  TESTED, and its register limit stand as they were. *(2026-12-08, O88: the forms are 35, with 41 witness ids, not 39;
  compiler/DECLARATIONS-S3.md lists them at its end, "17a's forms, by witness". No form is OUT, as 17a says.)*
- MI7's facts are instances at fixed widths. The layer's lemmas are generic in n, which is outside `bv_decide`'s reach as
  stated. `mul` was not tried.
- No timing figure: build counts are not durations.
- Nothing about the MetaPRL arm of the layer, which is HELD by his ruling until the Lean arm lands.

## Limits
- The MI4 census keys a declaration by its file and its namespace-qualified name. A theorem renamed and edited in one commit
  would read MISSING, not DIFFER. None reads MISSING.
- MI4's root set is the audit names, which is wider than the scored roots (Addendum 32). Its one hit, `progress_rt`, is the
  progress theorem of Y5 (STAGE-L2-LEAN step 5).
- MI6 needs x86lean's source at s3's pin (`s3/.lake/packages/x86lean`). Without it, the instrument reads UNREADABLE (rc 2), and
  `reproduce.sh` reads DIFF.

## Addendum 1 (2026-11-30, the 112th head): the non-author read, CONCUR, and MI4 carried in both branches
**The read.** evidence read RESULTS-18 at 5ae178a as a non-author (its record is in the seat, not in this repository; the bus
post is @117,892,437, its pre-append offset). It reads **CONCUR on all seven cells**, as Addendum 32 declares them. It re-derived them as follows:
- `mi_counts.py all` and `mi7` print 95 lines, byte-equal to `harness/mi-counts.txt`, and its selftest reads 18/0.
- MI1, MI2 and MI5 were re-derived by shell over `ls-tree` and `log`.
- MI4 by a second axis: of the 23 lines removed from the scored Lean between 859bce8 and bba9714, exactly one is statement text.
  It also planted an insertion into `y5_open`'s statement (DIFFER) and a `have` into its proof (SAME) on the real Y5.lean.
- MI6 was read at the source and at x86lean 6f85116's semantics.
- The order of the commits was checked on two clocks.
- Finding 7 was driven on archives.
Its scan of the push range read CLEAN, and #117 merged as 792e4b7, pinned to 5ae178a.

**F1 (LOW), taken: MI4 is carried in both branches.**
- **Branch A, the cell of record: FALSIFIED.** Addendum 32 declared the root population before any count: every name the four
  Audit.lean files print at 859bce8 (345). `progress_rt` is one of them, and its text differs.
- **Branch B: HOLDS in text.** The repository's own roots are the names count.py scores (for L2, `L2.Y5.closed` and `L2.Y5.open`,
  that is `y5_closed` and `y5_open`). `progress_rt` is in no RESULTS file and not in harness/; STAGE-L2-LEAN names it only as
  step 5. Under that population, MI4's text census reads 0 changed.
  - Beside it, as finding 1 already says, `TripleIF` gained `∧ ¬ ArithFault c`. So y5_closed's and y5_open's meaning widens
    while their text stays the same.
- Addendum 32's population was declared first, and it can only move the cell toward FALSIFIED. So the cell of record stays
  FALSIFIED, and branch B is printed beside it wherever the cell is read.

**F2 (a note), answered: the INFORMED list was complete when it was committed.** This head had not read cec2727's message when
Addendum 32 fixed the root set (7fd5f16, 19:56:39 PST). It read the message after `mi_counts.py` (a59df7f, 20:03:05) had
printed `progress_rt` as the one DIFFER, while it was looking for the cause. RESULTS-18 (5ae178a, 20:09:39) quotes it as found
then. This is the writer's account: no tool records when a commit message was read.
