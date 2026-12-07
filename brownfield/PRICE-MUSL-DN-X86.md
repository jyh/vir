# PRICE-MUSL-DN-X86 — musl v1.1.2 `__dn_expand` at x86, priced before any Lean (STATUS-vir row 847; PRICE-MUSL-DNEXPAND §4 step 5)

Written 2026-12-06 by the 213th vir head on local branch `brownfield-layer`, after row 846 (RESULTS-DN-S4: `dn_claim : DnClaim`
over T's hardened term). **No Lean was run.** §1 is measured by committed tools, §2 is READ (named lines, not built), and every
figure in §3 is an ESTIMATE. **Every result this prices names B1's ASSUMED contract: `end` and `src` are offsets into base's
region, 0 ≤ src ≤ end ≤ its length (T's `--one-region`, not checked by T).**

## 0. A correction first: the W twin's x86 chain took 37 logs, not 21
PRICE-MUSL-DNEXPAND §4 step 5 priced x86 at "the W twin took 21 logs counted (rows 828, 830, 831: 5 + 12 + 4)". The 21 count
only the x86 statements, the witness and the walk. W's chain from its L2 value (row 823) to its x86 walk ran rows 825–831,
**37 logs, bf-904 … bf-940, each attributed by its RESULTS file:**

| stage (row) | RESULTS | logs |
|---|---|---|
| S12: typed lift, statics, Env, Transfer (825) | RESULTS-UNESC-W-S12 | 2 (bf-904, 905) |
| S3a: the dispatch's generic stage-3 rule (826) | RESULTS-UNESC-W-X86-S3A | 3 (906–908) |
| S3b0: the dispatch's rest bound (827) | RESULTS-UNESC-W-X86-S3B0 | 5 (909–913) |
| S3b: 29 block lemmas, in range at every state (827) | RESULTS-UNESC-W-X86-S3B | 4 (914–917) |
| S3d: hsrc discharged (827) | RESULTS-UNESC-W-X86-S3D | 2 (918, 919) |
| X1/X2 (828) | RESULTS-UNESC-W-X86-X12 | 5 (920–924) |
| M, C, B, R, G (830) | HEADLINE-UW-GROUND, X86-CODE, X86-WIT4, X86-WITRUN | 1 + 3 + 4 + 3 + 1 = 12 (925–936) |
| the walk (831) | RESULTS-UNESC-W-X86-MAIN | 4 (937–940) |
| **total** | | **37** |

The 16 logs left out (S12 and stage 3) are not optional for musl. PRICE-MUSL-DN-0B re-priced DNEXPAND's steps 3–4 (step 3: "the
S2B stages … statics, typed lift, CV0/CV: 6–10 logs") as R + H + S1–S4 and wrote that "the typing stage folds into S1–S4 as in
the W twin". **That is false of both:** W's typing was S12 at row 825, after its L2 value, inside the x86 chain; and R–S4 built
no typed lift (no file under Brownfield/S2B names DN: `ls Brownfield/S2B | grep -i -c dn` reads 0). So no stage of the musl
route had priced S12 or stage 3. This page prices them. Copies annotated in the same commit: DNEXPAND §4 step 5 and its total,
DN-0B §2, SURVEY-S2B-EIGHTH's x86 line, STATUS row 847. Not edited: the bus (append-only) and bank 212 (a dated record).

## 1. Measured
**The inputs.** W's chain ran through 16 Lean files under Brownfield/S2B (TypedUw, StaticsUw, EnvUw, TransferUw, SrcDisp,
SrcDispR, SrcUw, SrcUwL, SrcUwT, X86Uw, X86OutUw, CodeUw, X86WitUw, X86WitUwRun, X86WitUwGround, X86WitUwMain) and 9 generators
(mk_unesc_w_s12, mk_unesc_w_s3b, mk_unesc_w_s3d, mk_unesc_w_x86, mk_code_uw, mk_wit_uw, mk_wit_uw_run, mk_wit_uw_ground,
mk_wit_uw_main). **For dn_v2_j none exists**: 0 S2B files, 0 x86 generators (the DN generators mk_dn_0a, mk_dn_s1b, mk_dn_s4,
mk_dn_wit are L2's). Two of W's files are generic rules DN does not need (SrcDisp, SrcDispR: the tag dispatch, below).

**The vocabulary** (`python3 -I tools/dn_x86_census.py`, logs/dn-x86-census.out; new this row, tools/unesc_w_x86_census.py's
form: the subject dn_v2_j against the 15 terms through the hardened x86 chain, each CP1 byte-identical to its TL file).
`--selftest` 5 of 5 (logs/dn-x86-census-selftest.out); tools/dn_x86_census_mutants.py: N1 (dn_v1_j put in the population) reds
D4 alone, N2 (a parameter PLAIN only when never wrapped) reds D5 alone (logs/dn-x86-census-mutants.out).
- **2 NEW features, both T's flags:** `info:oneregion` (B1) and `info:liveload` (B4). **0 MORE.** B2 (`--ptr-eq`) is an Int
  `prim eq`, carried by all 15; B3 (`--int-phi`) leaves no info key.
- **Γ₀ = [dest, base], two caps** (9 of 15 terms carry two). TL 95,549 B: 1.39× W's 68,757 B, 0.30× the c-ares whole's
  323,692 B; 32 blocks against W's 29. (By the stage-3 planner's WALKED sum it is 0.77× W's: PRICE-MUSL-DN-0B §1. Two axes.)
- **PARAMETERS, NEW:** dn_v2_j takes three Int parameters, and **two of them (`ARG_end`, `ARG_src`, B1's offsets) are PLAIN:**
  they enter as `.const (.int ARG_x)` in the initial state tuple, not as an `ofInt` letOp's operand. **Every one of the 15
  terms reads PLAIN 0** (the whole's five, adler's two, strlcpy's one, … are each an ofInt operand; W has none). `ARG_space` is
  ofInt-wrapped, as every earlier parameter is.

**The typing forms** (row 843's tools/dn_typing_adds.py, object-MUSL/dn-typing-843.out, against the same 15 terms' proved typed
lifts): 3 forms NEW, none at a B-rule site: a checked `shl` at 32 bits (block 11, the pointer's offset), `cmp sle` and
`cmp slt` at 64 bits (blocks 7, 13, 17, 18).

**The stage-3 rules** (tools/letite_census.py on the TL file, object-MUSL/letite-census-dn-847.out): **14 let-bound `ite`s,
10 poison joins (`srcR_pj`), 4 selects (`srcR_sel`), 0 dispatches, 0 unmatched.** W had 20: 11 dispatches + 9 joins, and its
dispatches cost S3a and S3b0 (8 logs). Both of DN's kinds have a proved rule.

**Stage-3 size** (PRICE-MUSL-DN-0B §1, tools/weighted_planner.py --price): 32 blocks, WALKED 1,792,140, 3 FLAGGED (b11, b22,
b23), ≥ 35 declarations; W: 29 blocks, 2,327,510, 1 FLAGGED, ≥ 30.

## 2. Read against the Lean (named lines, not built)
- **The 3 NEW typing forms need no new rule.** `checkT`'s layer clause is one generic case, `.letOp (.m q)`
  (S2B/TypedS.lean:53); the compiler's fragment test accepts every layer op (compiler/VIRC/Fragment2.lean:5, and `Tm.ok2`'s
  letOp case checks only the operands); and S3's `s3ok` accepts every class, `chk .shl` and `cmp` at any width included
  (s3/S3/Lower3.lean:324–326, "Since Addendum 30 every class is accepted").
- **The PLAIN parameters are the one new thing at S12.** The split design (tools/mk_cares_whole_s12.py's docstring) decides the
  CLOSED core `.app fix state` by `decide +kernel` and takes each parameter off by a peel; the peels are lemmas about an
  `ofInt` letOp of a constant only (S2B/LowerRetype.lean:71–89: `checkT_ofInt`, `wfB_letOp_int`, `fnOk_letOp_int`,
  `ok2_letOp_int`, `lower2T_letOp_int_snd`). DN's state tuple holds `ARG_end` and `ARG_src` (the TL entry), so **DN's core is
  not closed** and the kernel cannot decide it at a free `en`, `src`. Three ways:
  (a) **a constant-irrelevance family** (checkT, wfB, fnOk independent of an Int constant's value; ok2 = the rest ∧ `inRange`
      of it, Fragment2.lean:16; lower2T moves it to the constant's word): the core decided at en = src = 0 and transported.
      Generic, reusable by any later B1 term. **Recommended.**
  (b) the S12 facts at each closed instance only: loses the generic x86 statement; the witness alone would stand.
  (c) a T change wrapping each offset in a letOp: changes the object R–S4 are proved over. Rejected.
- **Env:** two caps, EnvCv's `envRel_cap2` (the form EnvWj's `envRel_cap4` extends, mk_cares_whole_s12.py's docstring).
- **dn_claim meets G's premises in the whole's form.** The whole's X1 (S2B/X86Wj.lean:48–84) takes G's typed facts with one
  `inRange` premise per parameter (`hr1`–`hr5`), `envRel_cap4`, a no-fault premise `wj_noFaultPV` built from `query_wj`'s Triple
  (`obtain ⟨hsafe, hpost⟩`, X86Wj.lean:27), stage 3's `wj_srcInRange_typed`, and one rewrite by the Transfer's value. `query_wj`
  (GreenCaresWholeJTop.lean:36) is a `Triple` over a region conjunction with a `PostW` post; **`DnClaim` (GreenDnJ.lean:79) is
  the same kind:** `Triple (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD …) (PostDn …)`. Its premises B1, SpaceOK, MsgLen
  and Bytes ride as x86 hypotheses, as the whole's `hz` … `hLc` do, and they give the three `inRange`s (0 ≤ src ≤ en ≤ 65,535;
  space an i32). Two differences, neither a new lemma: DnClaim's binders sit under a `def … : Prop := ∀ …`, where the generators
  anchor on a theorem's explicit binders (one bridge declaration with explicit binders, inside S12's generated file); and the
  DriverCall carries two regions, `[dest, Ld, base, Lb]` in Γ₀'s order, where W's carried four.
- **X2:** dest is the written region; G_mem with ReadBackT reads it back, as `strlcpy_x86j_out` reads strlcpy's dst and W's
  X2 reads call. base is unchanged (PostDn), as W's s1, s2 are.
- **Stage 3:** both let-of-ite kinds have rules (§1). The block lemmas come from T's jumps, by mk_unesc_w_s3b.py re-aimed (it
  read W's 29 blocks; DN has 32 and two loops, the outer walk and the inner copy, to W's four). Whether B3's phi slot or B4's
  re-read meets the stepper unaided at stage 3 is unread (S1b stepped both at L2 under `vrunVJ`, a different stepper).
- **The witness:** the closed stores exist (S1b's D1–D4, each `runD*` green by `decide +kernel`; D4 returns 3 and writes
  `[128, 0]`), and S4 states the claim at D1 and D4. W's M step (1 log) measured its source run; DN's source run is proved, so M
  counts only the word machine's steps. DN has parameters, so its code facts follow the whole's CodeWj (one instance), not W's
  CodeUw (every store: W has none).

## 3. The steps (ESTIMATES in logs)
| step | what | logs | W's actual |
|---|---|---|---|
| S12 | the constant-irrelevance family, red first; typed lift, statics, `envRel_cap2`, the Transfer from dn_claim through one bridge; a generator re-aimed from mk_cares_whole_s12.py (it has the peels; W's has none) | 3–7 | 2 |
| S3 | stage 3 over 32 blocks with no new generic rule; the planner prices each block first; S3b/S3d's generators re-aimed | 5–12 | 6 (S3b + S3d; S3a and S3b0's 8 were the dispatch) |
| X1/X2 | G and G_mem with dest's read-back; mk_unesc_w_x86.py re-aimed to the whole's parameterised form | 4–8 | 5 |
| M C B R G | the witness at D4: code facts at the instance, the two-region store, layout and machine, S1b's runD4 carried to the typed instance, the headline list regenerated and grounded | 7–14 | 12 |
| main | the walk at D4 | 2–5 | 4 |
| **total** | | **21–46** | 37 (29 without the dispatch) |

**The musl route, corrected:** steps 1–2 0 logs; R + H + S1–S4 21 logs spent (RESULTS-DN-S4); x86 21–46. **42–67 logs in all**,
against PRICE-MUSL-DNEXPAND's 42–61, whose x86 figure (21) left out S12 and stage 3.

## 4. The recommendation
**S12 first, and inside it the constant-irrelevance family red first**: the first place DN's PLAIN parameters meet a checker, and
the only new lemma this page finds. Its probe: the core decided at en = src = 0, and the family on a small fixture term (a red at
a wrong `inRange`). Then stage 3 (planner first), X1/X2, the witness at D4 (the store that writes dest), the walk. Each stage gets
its own predictions before its first build. Row 846's limits ride with every stage.

## LIMITS
- §1's vocabulary census is SYNTAX on T's AST and its PARAMETERS reading is TEXT over each TL entry (both print their limits);
  the typing forms are row 843's measure (T's AST, not Lean's typed term).
- §2 is read, not built: a generic clause read as covering a form is not a derivation of it.
- The census's printed header says "row-790 entries" for its 15-term population (CW.report's wording); the population is the
  13 row-790 entries plus `cares_whole_j` and `unesc_w_fixed_j`, as the tool's docstring says.
- Row 846's limits: `Triple` is fault freedom plus partial correctness; B1 is assumed; MsgLen is a hypothesis.

## What would show this page wrong
- The constant-irrelevance family not closing by structural recursion over the term (then S12 grows by a peel design for a
  tuple constant, and its range moves up).
- DnClaim's post not giving the no-fault premise in `wj_noFaultPV`'s form (`PostDn`'s shape against `PostW`'s).
- Stage 3 needing a rule for B3's phi slot or B4's re-read (letite_census sees let-bound `ite`s only).
- The re-aimed generators not taking DN's text (the B1 hypotheses' order, the `def`-bound claim).

## Found on the way (row 848, Python only, 0 logs)
tools/cares_whole_x86_census.py's `population()` selected "every EXTRA entry but the two cares_whole terms". cut_planner.EXTRA
grew after it (row 827's W twin, row 839's two musl terms, registered for pricing), so **a re-run of that census read 16 terms
where its committed output reads 13, and a re-run of unesc_w_x86_census.py read 17 where its committed output reads 14** (its
subject inside its own population). Its selftest still passed 4 of 4: no arm reached the population. Fixed by selecting the
row-790 entries by that list's construction (a name equal to its TL file's stem without `TL_`). New arm X5 red first on the old
selection (logs/cares-whole-x86-census-selftest-848-red.out: X5 alone, both clauses), then 5 of 5
(logs/cares-whole-x86-census-selftest-848.out); mutant M5 (the old selection) reds X5 alone, M1–M4 unchanged
(logs/cares-whole-x86-census-mutants-848.out); **both committed census outputs regenerate byte for byte** (cmp 0: 13 and 14
terms). No committed figure was wrong: both outputs were made before EXTRA grew.
