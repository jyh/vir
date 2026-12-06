# PRICE-CARES-WHOLE-X86 — the x86 lowering of the whole of c-ares `ares_create_query`, priced before any Lean (STATUS-vir row 798)

Written 2026-12-06 by the 189th vir head on local branch `brownfield-layer` at da51c88. **No Lean was run.** §1–§3 are measured
from committed artifacts, by committed tools or by reading named lines. Every figure in §4 is an ESTIMATE, marked so. The
template is the hardened x86 chain (PRICE-AGENT-FIX-X86's table): value → typed + statics → src (stage 3, per block) → x86 (G)
→ closed witness → main side. Its population is the 13 hardened programs through x86 (HARDENED-SUMMARY §1).

## 1. (a) Does the route take the whole's term? Measured, then read against the Lean
**The census.** `python3 -I tools/cares_whole_x86_census.py` (logs/cares-whole-x86-census.out) counts T's AST features in the
whole's hardened term (`cut_planner.EXTRA`'s `cares_whole_j`) against the 13 x86-chained hardened terms. The population is
derived from `EXTRA`'s row-790 list, and each term must regenerate its TL file byte for byte (CP1). Each of the 13 has an
`S2B/X86*j.lean` stage file. Its `--selftest` arms X1–X4 (a planted prim reads NEW, a member reads 0 NEW, a TL mismatch is
refused, one planted store moves its count by 1) each red under a backward mutant in a symlinked mirror
(tools/cares_whole_x86_census_mutants.py, logs/cares-whole-x86-census-mutants.out). **One miss, disclosed:** X2's first form
took the last population term, which carries no feature of its own, so the carriers off-by-one mutant redded X1 alone and X2
could not reach it. X2 now takes a term with a unique feature (crc32_cvj), and the mutant reds X1 and X2, as re-predicted
before the rerun.
- **6 NEW features:**
  - Γ₀ of FOUR caps (`[name, bufp, buflenp, call]`); the population's maximum is 2.
  - The three flags' info keys (`heapcap`, `outtag`, `gepchain`). Their OUTPUT is in node kinds the population carries: loads,
    stores of ints, and `letE`-bound `ite` probes. No `free` or `alloc` op occurs.
  - `letE<-ite:ret/ret`, 4 sites: the LLVM `select` on `max_udp_size != 0` (b4, b52).
  - One `bits w16` constant: the `id` slot's zero. `id` also enters by `ofInt .w16`, which the census folds into `m.ofInt`.
- **21 MORE features** (counts above every population term's). **Size:** the TL file is 323,692 B, 5.73× the largest (adler,
  56,480 B). State projections (`opd:snd`) number 32,337 against a maximum of 2,880: 11.2×.

**Read against the Lean, construct by construct** (READ, not built):
- **Four caps.** Every template's `EnvRel` is `envRel_cap2` (S2B/EnvCv.lean:14), a two-`cons` proof that names no program. A
  four-cap twin is the same proof with four conses. `DriverCall` takes 8 words.
- **The select.** `checkT`'s `letE` clause checks the bound code at `retypeT`'s annotation (S2B/TypedS.lean:50). That
  annotation is `inferT`, and `inferT (.ite _ e₁ _) = inferT e₁` (compiler/VIRC/Infer.lean:38): the then-arm's type, so the
  select types under the existing checker. Stage 3 has one head lemma per probe shape (`pj_head_ret`, S2B/SrcRJ.lean:47). A
  select's head returns one of two atoms on an unchanged store: one new generic lemma of that size.
- **`bits w16`.** `Width` has `w16` (l2/VIRL2/ModInt.lean:14), and `VRel.bits` is generic in the width.
- **Statics are measured, not read.** RESULTS-CARES-WHOLE-0A W0A2: `wfB`, `fnOk` and `ok2` hold on this term at concrete
  arguments by `decide +kernel` (bf-699, 61.5 s with the queue). The size is not a wall for the source-side checks.
- **Verdict (a):** no construct lacks a rule at stages 1, 2 or 4. Stage 3 needs one small generic head lemma. The new risk is
  SIZE: the typed lift's `rfl`, the table bound and the witness's `decide +kernel` all evaluate a term 5.7× to 11× the largest
  one done.

## 2. (b) Stage 3, per block. Measured (PRICE-CARES-WHOLE-LEAN §1, unchanged)
From logs/weighted-planner-price-cares_whole_j.out, verbatim:
`SUMMARY cares_whole_j PINNED: 56 blocks; sum 3581396; max 439535 (b46); flagged 2 (b46 while.end 439535, b51 for.end145 419109); declarations ≥ 60`
`SUMMARY cares_whole_j WALKED: 56 blocks; sum 4765578; max 599593 (b46); flagged 2 (b46 while.end 599593, b51 for.end145 579167); declarations ≥ 60`
- At risk under WALKED, between 150,000 and θ = 200,000: b10 163,311, b13 196,279, b14 183,355 and b40 162,585.
- The limits printed with that log ride here: 34 joined `letE`, none measured; per-block cost; the stepper's weights are m2's.
- **The precedent:** the hardened 1.11.0 writer's stage 3 is S2B/SrcEj.lean, 468 lines for 33 blocks: one frame and one lemma
  per block, then one theorem over any store with `Ln ≤ 2^60`. It was generated from the plain file (mk_cares_enc_cvj_s3.py).
  The whole holds those 33 blocks at another slot layout (every slot moves) plus 23 new blocks.

## 3. (c) What row 792's value hands the composition, against what the template carries
- **The template carries the RETURN VALUE only to x86.**
  - The writer's Transfer stage, `wj_value_typed` (S2B/TransferEj.lean:36), proves both the value and the final store
    (`∃ σq … RegionAt q0 Lq (put q0 (enc s).1 fq)`).
  - Its x86 stage applies G and rewrites by the value alone. G is `S3.B.G.compile_x86_noovf` (S2B/X86Gen.lean:17).
  - G concludes `R3 C p L (.done ws, m') … ∧ VRel … σ' τ (valOf w) ws`, taking `m'` from `VIRC.B.compile_refines_noovf`
    (S2B/NoOvfSrcT.lean:41, the THIN chain G imports), where `m'` is unconstrained. [Corrected by the same head: the first
    commit cited the FAT twin, S2B/NoOvfSrcB.lean:318, which states the same conclusion in namespace `VIRC`.]
  - R3's done case carries `Common`, which includes `VIRBridge.Rep m' cpu.mem L.live` (s3/S3/Rel3.lean:105, :113). So the
    CPU memory represents `m'`, but nothing ties `m'` to the source's final store `σ'`.
  - **Measured:** `MemRel` occurs 0 times in all 36 hardened x86 files (`S2B/X86*j.lean`, `S2B/Item5X86*j.lean`, by
    `grep -c -F MemRel` per file). The control reads 2 in EnvEj.lean and 2 in LoaderB.lean.
  - **This is a LIMIT, not an error.** Each statement says exactly this. It must ride with any citation of a hardened x86
    headline for a program that writes memory: both writers, strlcpy, sum_copy and the unescapes. Each claims its return value
    at x86, not its output.
  - **Its copies, searched:** `python3 -I tools/x86_mem_prose_census.py .` (logs/x86-mem-prose-census.out) flattens the 631
    tracked pages and prints every sentence that names x86 and an output-memory word (a planted control is found). Of its
    45 sentences, 8 are this page's and none says an x86 THEOREM covers output memory; most are "writes the red".
    RESULTS-ORACLE-SUDO's headline, "clang's x86-64 code returns … the tag our x86 theorems prove our code returns, and writes
    spec's bytes", has clang's native code as the subject of "writes", which its oracle measured. It is read as correct, not
    edited.
- **For the whole, the return value alone is the return CODE** (0 or EBADNAME). That is the least of what `queryW` proves:
  `*bufp`'s tag, `*buflenp` and the heap's query bytes would not reach x86 by the template.
- **What exists to carry memory:**
  - `VIRC.compile_refines_mem` (compiler/VIRC/Driver.lean:31, DR-1) and `S3.compile_refines_mem_R` (s3/S3/SrcR.lean:32) add
    `Layout σ' lay ∧ MemRel lay σ' m'` (and `σ'.R = σ.R`) to the finish branch. Both are stated for `HasType₂` programs.
  - `S3.driver_x86_R` (s3/S3/SrcR.lean:143) carries this to x86 for the router's `[tcap] → tcap` loop.
  - The THIN B chain's `SRel` (S2B/Sim2T.lean:398, namespace `VIRC.B`) carries `Layout` and `MemRel` on its run case
    exactly as VIRC's does. [Corrected: the first commit cited the FAT twin, S2B/Sim2B.lean:651, which has the same case.]
    `noAF_of_srel` (S3T/Sem3.lean:151) and `srel_reach_R` (:161) are already ported.
  - So a B twin of DR-1 (with `_R`) and a **G_mem** (G's proof with that twin in place of `compile_refines_noovf`; `lift3u`
    and `word_no_fault` unchanged) are generic: one proof each, once.
  - Then, per program, `MemRel` and `Rep` give the CPU's word at each live cell's address. A cell is live in `σ'` because the
    regions are kept and `hlive` covers the start.
- **The entry.** `queryW` is a `TWV` (GreenCaresWholeJ.lean:41): a Triple from the dispatcher's tag-0 state, with every slot a
  parameter. The template's value stage is over the whole cap-var program, entry included. The top-level bridge is NOT done:
  the five `ofInt` letOps, then the app into the fix at `sW 0` with T's initial tuple. It is new, and small.

## 4. The price (ESTIMATES, from the template rows above and PRICE-CARES-WHOLE-LEAN §3)
| option | what | logs (estimate) |
|---|---|---|
| V | the template's claim, the return code at x86. The top bridge (1–3); typed + statics + four-cap Env + Transfer, by the writer's generators re-aimed (3–6); stage 3, 56 blocks, b46/b51 cut into ≥ 3 declarations each, plus the select head lemma (7–15); x86 by G (2–4); closed witness and main side (3–6) | 16–34 |
| M (recommended) | V, plus the generic B-variant DR-1 and G_mem, red-first by a mutant that drops `MemRel` (2–4), plus the whole's read-back of `*bufp`, `*buflenp` and the heap at x86 (2–5) | 20–43 |

**Recommendation: M.** For this function the return code alone is a weak x86 claim: its point is the buffer it builds. The
generic pair is once-for-all, and it would let any of the 13 hardened programs state its output memory at x86; that is not
proposed here. Order:
1. **A size probe first (1 log, P2):** `#eval` the compiled code's length and `S3.bytes` for the whole at concrete arguments.
   The witness's `decide +kernel` runs over that code. crc32's witness once ran 17 min 30 s at ~22 GB resident
   (RESULTS-HARDENED-GS-5b GW2), though that was its 256-cell table's data. Re-price the witness row from the probe.
2. **G_mem** (generic), its predictions pinned first.
3. **The whole's chain, one stage at a time**, each priced from the one before (the row 722 form).
Priority stays P2, behind any O95 act.

## What would show this price wrong
- The typed lift failing on the select or on four caps: §1's reading of `checkT`/`inferT` is the only basis for "no new rule"
  at stage 1.
- The size probe showing a compiled code whose `decide +kernel` facts do not close within the hardened witnesses' budgets
  (`maxHeartbeats 4000000`): then the witness row is the first work, not the last.
- DR-1 not porting to the B variant by renaming. Its proof reads SRel's run case, `s2_init`, `s2_run`, `sim2_step` and
  `stepW_done_mem`; a B difference in any of these moves M's generic row up.

## ADDENDUM 1 (2026-12-06, the same head): the size probe measured (row 799, RESULTS-CARES-WHOLE-X86-SIZE)
- **The whole's compiled code is 23,001,894 bytes**, 23.6× hardened adler's 973,681. Its one table body has 1,534,504
  instructions, 23.4× adler's 65,651 (bf-768, controlled by adler's total reproducing X86WitAdj's count).
  - §1's "5.7× to 11×" was too low by half; §1's SIZE risk stands, larger.
  - Why the lowering grows faster than the term is not measured.
- **Stage 1 by evaluation:** the checker ACCEPTS the four-cap typed lift, selects included (bf-767, `(false, true, false)`).
  §1's reading holds as far as `#eval` reaches; the kernel's `rfl` on it is not run.
- **The witness row is re-priced.** The template's witness evaluates the code facts in the kernel: an exact byte count, a
  bound, and a concrete walk at a fuel over the program.
  - At 23× the largest count that closed, that is unmeasured.
  - bf-767 shows the generic byte sum already exceeds the interpreter's stack on this program.
  - So the witness's code facts need a NEW method before any witness pin. One candidate is a structural bound proved once
    over the lowering, in place of an evaluated count. Its price is unread.
  - Option M's witness row "3–6" is withdrawn. M reads **17–37 logs plus the witness, unpriced**. Its stages before the
    witness (generic pair, top bridge, stages 1–4) are unchanged.
- The order in §4 stands. Row 800 (G_mem, generic) comes next. The whole's chain (row 801) then runs to its x86 statement
  without a closed witness, and the witness's method is priced as its own row.

## ADDENDUM 2 (2026-12-06, the same head): §3's limit, for the reader who cites a headline
§3's finding stands of every value-only headline: each states its return value, not its output. Rows 800 and 803–804 add,
beside six of them, an OUTPUT twin with the same binders, which states the output region's contents in the CPU's memory at the
x86 done state:
- `cares_p1_x86j_out` and `cares_fixed_x86j_out` (the c-ares writers);
- `unesc_p1_x86j_out`, `unesc_b1_x86j_out` and `unesc_x86j_out` (sudo's p1, B1 and D6 unescapes);
- `strlcpy_x86j_out`.
They are built on G_mem (RESULTS-COMPOSE-MEM-T) and two generic read-back lemmas (RESULTS-READBACK-T, -T-2, -T-3, -T-4).
m2 and sum_copy have none yet (RESULTS-READBACK-T-4, its last section).
LATER (2026-12-06, the 194th head, desk ADZ): both have one now, so all eight memory-writing hardened programs (row 804's family; nine `_out` statements with the whole's) state their output at x86:
`unesc_m2_x86j_out` (row 812, RESULTS-READBACK-T-5) and `sumcopy_x86j_out` (row 813, RESULTS-SUMCOPY-OUT; the frame's contents
are over T's −1 fill at entry). The limit above still rides with any citation of a value-only headline.

## Limits
- The census is syntax. A feature the population carries can still be new in combination (a store into a fourth cap). The
  typing, statics and stage-3 verdicts are Lean's, and only 0a's are measured on this term.
- Nothing here is built. The x86 decoder side stays paris's (O3). What row 792 does not claim (CARES-WHOLE-SUMMARY "What is
  NOT claimed": the W twin's deviations W4–W6, the heap-cap trust, termination) carries into every option above unchanged.
