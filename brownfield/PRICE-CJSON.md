# PRICE-CJSON — cJSON_Minify v1.7.10 through the chain its predecessors took (row 916), priced before any Lean

Written 2026-12-08 by the 246th vir head on local branch `brownfield-layer`. **No Lean was run.** The predictions were pinned at
e8a2b4bd (PREDICTIONS-PRICE-CJSON) before any tool read the term; they are scored in §6. Every figure marked MEASURED is
printed by a committed tool into `object-NEXT887/price916/`, and `bash object-NEXT887/price916/run_916.sh OUT` (from
brownfield/) regenerates all of them (`diff -r` against that directory: only the script differs). Step figures are ESTIMATES
by the pinned rule. A price is information for the 12-14 review: **the choice of program is his.**
DECLARED (row 910): `--void-ret` reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.
**[2026-12-08, row 917] ADDENDUM 1 below supersedes the term's figures (TL size, sha, NEW) and the x86 S3 row: the term now
carries `--bool-not`, NEW holds no term construct, and the price is 49–151.**

## 1. The subject, measured
- **The term.** T at the x86 population's hardened recipe (`--layer --no-default --cap-var --movechk --poison-join`) plus
  `--void-ret`: ACCEPTED, **49 blocks**, layout `[into, json.addr, json, 24, 36, 37, 49]`, both pointer slots (`into`,
  `json.addr`) into json's one region. TL file Brownfield/TL_cjson_minify_mcvj.lean, 67,233 B (sha256/12 a2c8acaf6671),
  written by T and reprinted by tools/tl_reprint.py (71/71). *[row 917: superseded, ADDENDUM 1]* `--bool-not` reads no line in a layer term: the text with it is
  byte-identical.
- **Registered as `cut_planner.PRICED` `cjson_j`, a new list**, not EXTRA: EXTRA's flag sets are the REC modes of
  object-NEXT887/reach_887.py, so an EXTRA entry would have added a mode to the r887 kit's recorded runs (a population chosen by
  exclusion). PRICED is read by weighted_planner `--price`, block_tree, back_edges and tl_reprint, and by nothing that
  builds a mode list or a census population.
- **Loops** (tools/back_edges.py, back-edges-*.out): **4 headers**: b3 (the outer `while (*json)`), b15 (`//`), b23 (`/*`),
  b32 (the string literal). Each inner back edge steps x.2 (json) by 1 (the string loop also x.1, into); the outer latch b46
  changes no slot (json moves in the branch blocks before it). Templates: v1.1.2 2, M2 2 (E1's control), the c-ares whole 6.
- **Stage-3 weight** (weighted_planner `--price cjson_j`, weighted-cjson_j.out): WALKED **3,909,020** over 49 blocks, max
  224,595, **5 FLAGGED**: b31, b36, b37, b38, b39, each 224,595, the five `*into++ = *json++` copy sites, each of M2's copy-loop
  shape (M2's b20 233,503). Templates: M2 1,643,180 (max 240,132, 3 flagged), v1.1.2 1,792,140 (240,132, 3), the c-ares whole
  4,765,578 (599,593, 2).
- **Against the 17 terms through x86** (tools/cjson_x86_census.py, x86-census-cjson_j.out): **NEW 2**: `info:voidret` (the
  declared deviation) and `opd:prim:or/2`, ONE site: row 511's layer reading of the `/*` loop's `!` (`%lnot = xor i1 %36, true`)
  as `or[and[A, not true], and[not A, true]]`. **MORE 2**: loads 78, probes included (population max 70), `sext` 17 (max 13). Γ₀ 1 cap (4 of
  17 have one). **0 Int parameters**, so no caller contract rides with it (musl's two PLAIN parameters carry B1's). **In place:**
  json's cap is both data-loaded and stored (x.3); NOT new by syntax (sum_copy's frame, the c-ares whole's heap); the trailing
  writer's invariant (cells at or past json keep their input bytes) is a proof shape no census here can see.
- **`or` reaches no unbuilt compiler code:** compiler/VIRC/Lower2.lean lowers `.or` to `.arith .bor`, and s3/S3/Lower3.lean has
  its `.or` case. It is new only to the brownfield chain's own lemmas (typing, stage 3).

## 2. The templates' measured logs (tools/chain_logs.py, chain-logs.out)
Each log in a chain's declared span goes to the EARLIEST stage whose RESULTS files cite it; the span ends are checked against
their stages' citations. Its selftest reproduces PRICE-MUSL-M2-X86's v1.1.2 x86 figures (3 · 8 · 5 · 13 · 3 = 32).

| stage | musl v1.1.2 | musl M2 | c-ares whole |
|---|---|---|---|
| SPEC | — | 3 | 3 |
| 0A | 1 | — | 1 |
| R: the bug release refuted by a fault | 2 | — | — |
| H: the bug release diverges | 4 | — | — |
| L2 S1 · S2 · S3 · S4 | 4 · 3 · 5 · 3 | (term + total 2; versions vs v1.1.1 2) | 3 · 6 · 35 · 16 |
| x86 TOP | — | — | 2 |
| x86 S12 · S3 · X1/X2 | 3 · 8 · 5 | 2 · 6 · 4 | 4 · 40 · 7 |
| witness (M C B R G; the whole's size + witness) | 13 | 12 | 26 |
| main | 3 | 3 | 3 |
| versions vs v1.1.2 (L2, x86, witness) | — | 8 | — |
| **total** | **54** (bf-941..994, 0 uncited) | **42** (bf-1021..1062, 0 uncited) | **146** (bf-696..873) |

The c-ares span also holds 28 UNCITED logs and 4 ABSENT numbers (bf-741 "was never run", RESULTS-CARES-WHOLE-S3C-2B). Of the 28,
20 are the shared X2 machinery and other programs' `_out` twins run inside the span (ComposeMemT, ReadBackT, X86Out*, OutGround,
bf-769..787 and 868), and 8 are the whole's own probes that no
RESULTS file cites (bf-719..721, 747, 759, 855, 870, 871). So its 146 is a floor, and 154 the most its own uncited logs add.
*[2026-12-08, row 918] RESULTS-CHAIN-LOGS-918 measures seven more chains; one, the sudo W twin (57 logs), has this table's
stage shape. As a fourth template it would move L2 S2's floor to 2 and main's ceiling to 4 (49–151 would read 48–152); this
page is not re-priced by it.*

## 3. The steps (the pinned rule: [cheapest, costliest] template at each stage, widened only for a measured reason)
| step | cJSON | reason beside the rule |
|---|---|---|
| SPEC (a Python mirror against the native table of row 888, then the Lean definition with examples) | 3 | |
| 0A | 1 | |
| R: v1.7.10 refuted by faults | 2–4 | widened +2: TWO fault classes (RESULTS-CJSON-DIFF: 3,189 reads at n, 251 at n + 1), v1.1.1's R one |
| H: v1.7.11 diverges on "/a" | UNPRICED | T refuses v1.7.11 (three static helpers: 4 defines; the r887 page) |
| L2 S1 · S2 · S3 · S4 | 3–4 · 3–6 · 5–35 · 3–16 | 4 loops lie between the templates' 2 and 6: no widening |
| x86 TOP | 2 | one template ran it (musl's chains had none) |
| x86 S12 | 2–4 | |
| x86 S3 | 6–42 | widened +2: the NEW `or` (a generic rule red first, the S3a form) |
| X1/X2 | 4–7 | |
| witness | 12–26 | |
| main | 3 | |
| **total** | **49–153** (L2 20–69 · x86 29–84), H unpriced | |

**Two readings beyond the rule (analogies, not the rule):** by blocks from v1.1.2 (54 logs at 32 blocks; cJSON 49): **≈ 83**; by
WALKED weight between v1.1.2 (1,792,140 → 54) and the c-ares whole (4,765,578 → 146), cJSON's 3,909,020 at w = 0.712: **≈ 119**.
On the measures every template shares (caps, blocks, weight, loops, parameters), cJSON sits between musl and the c-ares whole.
It has one cap and no parameter contract, like neither.

## 4. What this price does not cover
- **The fix.** The shipped v1.7.11 is refused by T (helpers) and hangs on "/a"; v1.7.12 adds `else { json++; }` (read upstream,
  not in the kit). An agent-written fix (item 5's shape, as M2 was for v1.1.1) is the other arm. The one measured ratio of a fix
  chain re-aimed from its release's chain is M2's 42 against v1.1.2's 54. Not priced: which fix is the review's choice.
- **The domain.** v1.7.10 is safe only where every string and `/*` comment closes before the terminator (11,111 cases: 3,440 read
  past it). Its Triple's precondition is that domain, as M2's claim carries its bound, and the SPEC returns `none` outside it.

## 5. Recommendation (if he chooses cJSON)
SPEC, 0A and R first (6–8 logs: the native table exists, so the SPEC's mirror is checked before the Lean definition), each stage
pinned blind with a red, at PRIO=P1. **Re-price at L2 S1**, where the loop invariant first meets the in-place shape. Ask the
fix question at the same review: v1.7.12's text needs a T rule for helper functions; an agent fix needs none.

## 6. Predictions scored (PREDICTIONS-PRICE-CJSON, pinned e8a2b4bd)
- **PC1 HOLDS.** (a) tl_reprint rc 2, `UNTABLED Brownfield/TL_cjson_minify_mcvj.lean`; (b) rc 0, population 72 = 71 rows + 1
  EXEMPT, 71/71 IDENTICAL; (c) `CP1 subject control: T --lean IDENTICAL`.
- **PC2 HOLDS.** No `boolnot` in info; `cmp` 0 with and without `--bool-not`; `voidret=1`. *[2026-12-08, row 917: true of T
  at f9dc064b; since row 917 the flag reads the `/*` loop's xor in layer mode: ADDENDUM 1.]*
- **PC3 FALSE as worded.** 49 blocks (in 45–65) and below the c-ares whole, but the TL file is 1.03× M2's (67,233 against 65,427
  B), not 1.2× to 3×: 49 blocks of small byte tests cost about what M2's 28 cost.
- **PC4 HOLDS.** 4 headers: b3, b15, b23, b32.
- **PC5 FALSE as worded.** Max 224,595 below 240,132 holds; WALKED 3,909,020 is above 3,000,000, and 5 blocks flag, not ≤ 2.
- **PC6 FALSE as worded.** MORE 2 (≤ 2) and Γ₀ 1 hold; NEW is 2, not 1: `opd:prim:or/2` (row 511's `xor` reading).
- **PC7 HOLDS.** 0 PLAIN (no Int parameter at all).
- **PC8 HOLDS.** chain_logs' L1: 3 · 8 · 5 · 13 · 3 = 32; its selftest 4 of 4.
- **PC9 FALSE as worded.** The floor, 49, is above M2's x86 chain (27); the ceiling, 153, is not below the c-ares whole's 146:
  the rule takes the c-ares whole's figure at nearly every stage and adds two widenings.

## Tool changes (each red on its mutant: tools/row916_mutants.py, 10 of 10 red exactly their named arms)
- tools/cut_planner.py: `PRICED` (the list above) and FLAG_ARGV's `voidret`/`boolnot`; weighted_planner.py and block_tree.py
  read PRICED beside EXTRA; tl_reprint.py requires a row for a PRICED TL file too ("names 26"). Unchanged outputs, `cmp` 0:
  logs/cut-planner.out, logs/weighted-planner-price-cares_whole_j.out, object-MUSL/price-863-dn_m2_j.out; both planners'
  selftests pass.
- NEW tools/back_edges.py (E1–E3), tools/chain_logs.py (L1–L4), tools/cjson_x86_census.py (C1–C6; C1–C3 are dn_x86_census's
  D1–D3 shape, whose mutants ran there and were not re-run here).

## What would show this page wrong
- An L2 stage that needs the trailing writer's invariant as a new lemma family (the in-place shape), and so exceeds its range.
- The `or` refused by the typed lift (S12) rather than met at stage 3: then S12, not S3, carries the widening.
- A RESULTS citation that is context, not ownership, at the earlier stage (chain_logs' rule), which moves a template figure.
- A figure here that `run_916.sh` does not regenerate.

## LIMITS
A price in logs, not hours. The ranges come from three chains, and one of them (the c-ares whole) sets nearly every ceiling.
Syntax readings (the census, back edges, weights) do not see Lean's typing, statics or kernel. The two readings beyond the rule
are analogies on one axis each.

## ADDENDUM 1 (2026-12-08, row 917): the term under `--bool-not`; the x86 S3 widening WITHDRAWN; 49–151
- **What changed.** Row 917 (PREDICTIONS-T-BOOLNOT-LAYER, RESULTS-T-BOOLNOT-LAYER, 9 of 9 HOLD) made `--bool-not` read
  `xor i1 A, true` as `not A` in layer mode too. PRICED `cjson_j` now carries `boolnot`; the term is §1's with its one
  bool_xor(A, true) read as `not A`: TL 67,076 B, sha256/12 26a975fdaac7 (derived before the rule existed, then `cmp` 0).
  The new outputs are object-NEXT887/price917/ (run_916.sh, rc 0); §1's figures are price916/'s, the term at f9dc064b. From
  this commit on, `run_916.sh OUT` regenerates price917/ (`diff -r` with it: run_916.sh only), not price916/.
- **Measured (price917/).** Blocks 49, loops, WALKED 3,909,020 and the 5 FLAGGED blocks are unchanged (b26, the xor's block,
  is priced as a jump). Against the 17 x86 terms: **NEW 2, `info:voidret` and `info:boolnot`, both T's readings; no term
  construct is new** (`opd:prim:or/2` is gone; `.not` is carried by 16 of 17). MORE 2 unchanged.
- **Agreement unchanged.** cJSON's term under `--void-ret --bool-not` agrees with native ASan on 199,998 of 199,998 runs
  (18 modes), byte-identical to diff911/v1710.out; the 10 layer modes now run the new term.
- **The price.** The x86 S3 +2 rested on the NEW `or` alone (§3), and that construct is gone, so the rule's range stands:
  **x86 S3 6–40; total 49–151** (L2 20–69 · x86 29–82), H unpriced. The readings beyond the rule are unchanged (≈ 83 by blocks,
  ≈ 119 by WALKED). §3's other widening (R, +2, two fault classes) is untouched. The "what would show this page wrong" line on
  the `or` at S12 no longer applies.
- PC2 ("`--bool-not` reads no line in a layer term") was true of T at f9dc064b and is annotated where it is scored.

## ADDENDUM 2 (2026-12-21, row 919): after SPEC, 0A and R; the new price before L2 S1
**Spent: 5 builds** (SPEC 2, 0A 1, R 2) against 6 to 8. RESULTS-CJSON-SPEC-0A-R.md has the scores.

**What is left, by the same rule** (ADDENDUM 1's total less the three stages, 6 to 8): **43 to 143** builds. L2 S1 to S4 14 to 61; x86 29 to 82.

| step | range | what row 919 changes |
|---|---|---|
| L2 S1, the statement layer | 3–4 | the spec half of the template's S1 is done, so 2 to 3 is what the musl chain's S1b shows (an estimate) |
| L2 S2, the three inner loops | 3–6 | each has its invariant, tested by running |
| L2 S3, the outer loop | 5–35 | the same; the ceiling is the c-ares whole's, with four regions and a heap, and cJSON has one region |
| L2 S4, the whole claim | 3–16 | nothing |
| x86, all stages | 29–82 | nothing |

**The risk that this page named is smaller.** "An L2 stage that needs the trailing writer's invariant as a new lemma family (the in-place shape)": the invariant is now written, true at 89,713 arrivals on
13,124 inputs, and the in-place part of it is one clause, that the cells from w on are the old ones. The first statement of it was false in three places; without the run a proof would have met them.
The rule's range does not move for that: a tested statement is not a build. The two readings beyond the rule, less the 5 spent, read ≈ 78 by blocks and ≈ 114 by weight.

**Recommendation: go on to L2 S1 and S2 only, 6 to 10 builds, and stop again before S3.** S2 is the first stage that can show whether the invariants carry a proof as easily as they pass a test, and S3 is where the
range is widest (5 to 35), so the next price would rest on a measurement of this program and not of its templates.
**What the whole of L2 would buy:** for every closed string the term leaves `buffer s` *[row 1047: if it returns; `Triple` is partial, and that it returns is one step more, by `totalise`]*, for a program whose two CVEs are refuted in the same model; one more program with a full value theorem, and the first of the layer that
works in place. The x86 half is the dearer one and needs a decision of its own.

## ADDENDUM 3 (2026-12-21, row 1048): after L2 S1 and S2; the new price
**Spent: 11 builds** (SPEC 2, 0A 1, R 2, S1 3, S2 3). S1 and S2 together: 6, at the bottom of their range of 6 to 10.

| step | by the rule | now | why |
|---|---|---|---|
| L2 S3, the outer loop | 5–35 | **2–5** | eight more lemmas of S2's kind (DESIGN-CJSON-L2: four for white space, the two comments' openings, the quote, the plain byte); S2 took 3 builds for nine. The new thing in them is the length of the path before the common way back: 9 to 11 blocks for a plain byte, where S2's longest has 6 |
| L2 S4, the claim | 3–16 | **1–3** | one induction on (length, mode) over the eighteen lemmas (S1's `top_nil`, S2's nine, S3's eight), and `claim_of_top`, which is proved |
| x86, all stages | 29–82 | 29–82 | nothing measured |

**The left half of the table is now a measurement of this program and not of its templates; the right half still is not.** L2 would end at 14 to 19 builds in all, against the first price's 20 to 69 for the same stages (ADDENDUM 1).
What would show it wrong: a path of 11 blocks that passes the heartbeat limit in one declaration, or a byte's test that the read-back does not reach (`== 32`, 9, 13 have no instance yet).

**Recommendation: finish L2 (3 to 8 builds), then stop before x86.** At the end of L2 there is a theorem that can be said in one sentence: on every closed text the term leaves the SPEC's buffer *[row 1047: `CjClaim` says so of a run that returns; the total form is owed with S4]*. The x86 half is the dearer one, and
what it would add is known from the seventeen programs before it.

## ADDENDUM 4 (2026-12-21, row 1049): L2 is done
**Spent: 16 builds** (SPEC 2, 0A 1, R 2, S1 3, S2 3, S3 3, S4 2) against the first price's 20 to 69 for the same stages (ADDENDUM 1) and ADDENDUM 3's 14 to 19. S3 and S4 took 5, where ADDENDUM 3 said 3 to 8.
`cj_claim`, `cj_total` and `cj_runs` (RESULTS-CJSON-S4.md) are the theorem that ADDENDUM 3 spoke of, with the return in it. Neither thing that was to show the price wrong came: no declaration passed the heartbeat limit, and the
three missing instances of the byte's read-back were three lines.

**x86 is not started.** The range by the rule stands at 29 to 82 until it has a price of its own.

## ADDENDUM 5 (2026-12-21, row 1051): the x86 half, priced on this program
**No Lean was run.** The predictions were pinned at 11e67121 (PREDICTIONS-PRICE-CJSON-X86); the term's figures are printed by `tools/cjson_x86_price.py`, the builds of other programs by `tools/chain_logs.py` and the logs' own headers.

**The new range is 13 to 28 builds, for 29 to 82 by the rule.**

| stage | by the rule | now | why |
|---|---|---|---|
| TOP | 2 | **0** | `CjClaim` begins at the program's first state; only the c-ares whole's claim did not |
| S12: typing, statics, transfer | 2–4 | **2–4** | nothing moves it. 40 generators in the tree write such files, each for its own program. The nearest program is the c-ares count: hardened, one region, one capability, no Int parameter; its plain form took 3 |
| S3: every number of the run fits its machine word | 6–40 | **4–9** | below |
| X1, X2: the value and the buffer | 4–7 | **2–5** | the count took 2, musl's fix 4 with its two reds |
| the total form, with room | — | **1–2** | new since row 991: "the program reaches its answer", in place of "every run that returns" |
| witness | 12–26 | **4–8** | musl's fix took 12; 4 of them were for a run of the source (bf-1047 to bf-1050), which the total form does not need. One region here, two there |
| main side | 3 | **0** | a walk of the compiled program at one call; the total form says that it arrives |

### Stage 3 is most of the range, and it has to be done another way here
*[row 1055, the same day: the figures of this section hold, its reason does not. **The cells need not be known.** Stage 3 says that every state which the run REACHES has its numbers in range; it does not say that the run stops. A proof can
go by the number of steps, and then a cycle on which nothing moves is no obstacle: `srcR_family`, and beside it a term that goes round for ever and is in range (attempts/Read1055Probe.lean, bf-1394). Nor do the bounds ask for a cell: with
every load free to return anything, 0 ≤ into ≤ json ≤ L at each state, for buffers of 1 to 12 cells (tools/cjson_cellfree.py; a walk, not a proof). So there is **a second way**: the old rules with a count of steps, each of the 49 blocks
once, as for musl's fix, and one statement about the two indices for all of them; no rule about cells, no copy of the 38. Its cost is not measured. It is tried first, and the range stands until then.]*
*[row 1058, the same day: this second way read by a non-author. It stands, and two of its parts are firmer. (1) The rules with a count are not all renames: this term has 28 of T's poison heads, whose rule takes the run of a `let` apart, and a
jump's rule goes a step forward and a step back. All of them are proved now, for any program (attempts/Read1058Probe.lean, bf-1399, the first build). (2) An induction needs the statement about the indices kept from EVERY state that has it, not only
from the reached ones, which is all that cjson_cellfree.py looks at. It is: each of the 49 blocks of T's own term, from every 0 ≤ into ≤ json ≤ L, L 1 to 8, keeps it at every jump; no number is computed from a cell, and the largest is L + 2
(tools/cjson_inductive.py; a walk, not a proof). The later stages ask for the end of the run only on closed texts, and `cj_runs` has it.]*
- **The way of the templates does not close.** It speaks of every store with the same regions and forgets the cells between two blocks. This term has a cycle of 17 blocks on which no index moves: a slash, a slash, into the `//` comment, a
  newline, and back to the outer loop. A run never goes round it, because one cell cannot be a slash and a newline; a proof that forgets the cell cannot say so. Every such cycle passes block 19, the exit at the newline.
- **With the cells known, it is L2's proof again.** Apart from six rules and definitions, L2's 120 declarations fall into three kinds. 39 look into a block (334 lines). 38 only put those together (364 lines), and never say what the statement at a block
  is, so their text can stand over another statement *[row 1055: 35 of them; `TC_congr`, `claim_of_top` and `cj_runs` do look into it]*. 43 do not speak of blocks at all. So stage 3 is the 39 again with the stage's own stepper, and a copy of the 38 by script.
- **Three small rules are missing:** a load that gives the cell's value, a store that says which cell changed, and a test that hands its fact to each side. L2 has all three; stage 3 has them only without the value, the cell and the fact.

| part of S3 | builds |
|---|---|
| the three rules, and the two heaviest kinds of block with them | 1–3 |
| the 39 blocks | 1–3 |
| the 38, copied | 1–2 |
| the red file | 1 |

**The first build that can prove this price wrong** is the first line of that table: the three rules, then a copy block (39) and a test with two exits (13), in one file. If a block passes the heartbeat limit there, or the range
check does not close with a cell's value in the state, then stage 3 goes back to the rule's 6 to 40. It comes first if the answer is yes. *[row 1055: the same two blocks, but by the second way first; the way with the cells is what is left if
that one fails.]*

### What it would add for a reader
- The one sentence of RESULTS-CJSON-S4 about the compiled program: for every closed text the x86 code reaches its return with the SPEC's bytes in memory. The compiled function could then be run as bytes, as the programs of s4/ are, with a theorem about what it leaves.
- The first program of the layer at x86 that reads and writes the same buffer.
- **Not new:** nothing about the compiler. The theorem is one more application of the general one, as the 28 programs before it are.

### Scores
| id | verdict | measured |
|---|---|---|
| CX1 | **HOLDS** | 67 edges, 14 of them always move an index; one strongly connected part of 17 blocks is left, and b19 is on every cycle in it *[row 1055: found again in the LLVM text, without T: two such cycles, 17 blocks by the newline and 16 by the NUL. The second sentence of CX1, "the cells have to be known", is FALSE]* |
| CX2 | **FALSE** | three rules are missing, not one, as soon as the cells are known; and CX1 says that they must be *[row 1055: they need not be]* |
| CX3 | **FALSE, and a bad question** | the closed calls were made for 27 programs together, and strlcpy, the trial, was in 8 of those builds. More to the point, each took its closed arguments from an old witness, so none of them shows what a new program pays |
| CX4 | **HOLDS** | none of the 40 takes a program's name; their options are for dry runs and output folders *[row 1055: which 40 is written nowhere, and searches by name give 28 to 79; none of the 30 whose usage line the reader saw takes one]* |
| CX5 | **HOLDS** | 13 to 28 |

### Limits
- No program has gone through the whole x86 chain since row 991 changed its form. The witness and the total form are priced from the parts of older chains, not from one that was done this way.
- Stage 3's figure rests on counts of proofs, not on a proof. "The text can stand" was read from the names in it.

**Recommendation: yes, but after the layer has landed, and with a stop after the first build if it goes against the price. The default is that x86 is not started.**
