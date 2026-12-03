# SURVEY — STATUS-vir row 590: the fifth program through the x86 edge

Written 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, after rows 585, 586 and 588.
**A SURVEY, not a scored census:** nothing here is a prediction. Its counts are by script: tools/s2b_next_census.py at HEAD (rc 0;
the control, crc32_z.O0.ll letOp 108 = 90 `.m` + 18 load, is reproduced) and a count of `logs/bf-*.log` with their `saltbuild
EXIT=` lines. The next row pins predictions for the chosen program's first stage, before its first build, as rows 585–588 did.

## 1. The population: 21 .ll files under object*/
| class | programs | why |
|---|---|---|
| **done** (4) | crc32_z, strlcpy, unescape_packed_fixed (D6), adler32_z | rows 580, 585, 586, 588 |
| **rejected by T** (5) | unescape, unescape_fixed, plant_R1.O1, plant_R2.O1, sum_copy.O1 | a ptr slot holds `add.ptr` (not a region base); `select` is outside the first subset |
| **no safety theorem, by design** (5) | unescape_one and unescape_packed (sudo 1.9.5p1, the CVE-2021-3156 loop), unescape_one_m1 (the fix without `from[1] != '\0'`), plant_R1, plant_R2 (planted overflows of sum_copy) | each is a RED: refuted at L2 as a theorem (RefuteUnesc, RefuteUnescD6, Refute/RefuteP) |
| **census variants, not proof subjects** (3) | adler32_z_V1, adler32_z_V2, adler32_z_V2.nonuw | their sources say so (row 529); no green L2 proof of their own |
| **candidates** (4) | crc32_z_V1, unescape_one_fixed, unescape_one_m2, sum_copy | below |

## 2. The candidates
| program | cap-var term (census) | green at L2 already | what it would add through x86 |
|---|---|---|---|
| crc32_z_V1 | 108 letOp: 90 `.m`, 18 load | GreenCrc32 (safety), GreenCrc32V (value), over the non-movechk term | the table as a SECOND read region (two caps, strlcpy's shape). Otherwise crc32_z again, block for block |
| unescape_one_fixed | 36: 26 `.m`, 7 load, 3 store | GreenUnesc1 (safety), GreenUnescV1/V2 (value), over the movechk term | sudo's narrowed fix. D6, already through, is the same loop over k packed arguments, so its new reach is close to none |
| unescape_one_m2 | 30: 20 `.m`, 7 load, 3 store | GreenUnesc2 (safety under the CALLER's sizing); no value proof | a program safe only by its caller's contract (the room checks removed): the x86 statement would carry that contract as a hypothesis. RefuteUnesc refutes it without the contract |
| **sum_copy** | 20: 15 `.m`, 2 load, 1 store, **1 alloc, 1 free** | Green (safety + value), GreenStep (by the stepper), GreenP (poison mode: no uninitialised read) | **a local buffer, the commonest C shape, and with it the 12-04 page's open item: §3 item 2's bump allocator** (its 129th-head addendum: "Not covered: the bump allocator"). The plants are its refuted twins, so the square closes on a found bug and its fix |

## 3. The price, by this campaign's measured rates
- **A memory-free program, once the S2B infrastructure exists** (logs counted): strlcpy bf-255..270, 16 logs (6 EXIT=0);
  D6 bf-271..280, 10 logs (6 EXIT=0); adler bf-282..298, 17 logs (13 EXIT=0, 11 of them audit-mode: 7 measurements and
  profiles before the pins). Five stages each, every stage green at its first build in D6 and adler. **So crc32_z_V1,
  unescape_one_fixed or unescape_one_m2 costs about 10–17 builds**, plus a cap-var port of its green files (cv_port.py; D6's
  wrapper shape). m2 has no value proof, so its stage 4 would state safety only, or a value stage comes first.
- **sum_copy needs the allocator first.** The brownfield brief's Addendum 7 priced it, read and never built:
  - item 2, S2-B alloc and free (a word-level bump pointer, a linear layout, `free` a no-op word, `after_free` the lemma the
    free case needs), 20–50 builds;
  - item 3, S3-B (lower the bump op to x86-64 and add its case to the S3 proof), 15–40 builds.
  - Calibration: item 1 of the same addendum (the typing and annotations, 15–45 builds) came in BELOW its band. Inside crc32's
    59 logs (bf-196..254, 22 EXIT=0), the program-independent part is the typing probe, chain and typed stage (bf-204..207) and
    the thin B chain with S3's B variants (bf-246..252): 11 logs. The annotations were T's `--cap-var` mode (row 564), Python with
    no build. Most of the rest was crc32's own SrcInRange (bf-213..243). That is one data point, so the band is kept, not
    narrowed.
  - **Total for sum_copy: about 35–90 builds for the allocator plus 10–17 for its chain**, against 10–17 for any other
    candidate.
- The allocator touches no L2 object and no frozen O95 object. S2-B and S3-B are new files in this tree, as rows 568–580 were.
  The 12-04 page's ask 2 (an L2 change) is "not yet", and this route does not need one.

## 4. Recommendation: sum_copy, allocator first
- **It is the only candidate that adds reach.** The other three re-run a done template on a near-copy of a done program. A fifth
  memory-free program measures the same thing a fourth time.
- **It is O111's whole square on one function.** The plants are found at L2 (refuted as theorems; their ASan faults matched by
  T's faults of the same access kind, row 480), and the fix (sum_copy) would be carried to x86. That is "a bug found, a fix
  propagated, the fix proved down to the binary's semantics".
- **It closes the 12-04 page's one open half of §3 item 2**, by the route its Addendum 7 priced, with no L2 change.
- **Order:**
  1. a pinned design of S2-B alloc/free (the bump's state, the layout equation, which S2 lemmas change), read against S2's
     proof before any Lean;
  2. the S2-B alloc/free proofs;
  3. S3-B's bump case;
  4. sum_copy's chain, stages 0a–4 by the template.
  Each step is pinned before its first build. Each runs at P2, beside O95 and never ahead (the 12-04 page's ask 1 default).
- **If the 12-04 sitting holds the allocator, the alternative is unescape_one_m2**: the cheapest candidate that adds a statement
  shape (a caller's contract as an x86 hypothesis), at about 10–17 builds plus a value stage.

## Limits
- §3's per-program counts are logs in a range, not a per-stage audit. Two ranges include measurement builds that a later program
  may not need.
- Addendum 7's allocator band is an estimate written before any of S2B existed. Its "what would show it wrong" clauses (an S2
  lemma that needs cap-free atoms by another route; S3 needing more than one instruction case; a T term that allocates inside a
  loop) are not yet checked against the S2B files as built. That check is step 1's first act.
- The census reads T's output, not the Lean side. sum_copy's cap-var TL file is not generated yet.

## Addendum 1 (2026-12-02, the 135th head): row 600, the sixth program is unescape_one_m2, and its pinned choice
sum_copy is through (rows 593–596, 599) and its square is written (row 598), so §4's named alternative is next.
- **What m2 has at L2:** `Brownfield.SM.unesc_m2_safe` (GreenUnesc2.lean:150, bf-156 EXIT=0, the three axioms), memory safety
  over T's `--movechk` term under the CALLER's sizing alone: `hzc`, from has a zero byte at some k with k + 1 ≤ Lu. There is no
  hypothesis on size, which m2 never reads, and no value theorem. `Brownfield.SR.m2_refuted_W3` (bf-156) refutes the triple
  without the contract.
- **The census line in §2 (30 letOp) read T without `--movechk` and without `--no-default`** (tools/s2b_next_census.py:45). The
  term the triple is about carries both. Measured by a scratch dry run of T at HEAD with `--layer --no-default --movechk --cap-var`
  (nothing written into the tree): 49 letOp (24 `.m`, 15 load, 10 store), 0 cap constants, 25 letE, 0 alloc, 0 free, 10 blocks.
- **THE CHOICE, between two arms:**
  - **(S) safety only.** Stages 0a–3 by D6's template with no value files. Stage 4 is G with NO value rewrite. The x86 claim:
    every terminating source run is matched by an x86 state R3-related to a word run that ends `done`, with VRel of the source
    run's own value, or S3's resource exit; `hzc` rides as a hypothesis.
  - **(V) a value stage first.** An L2 proof of what m2 returns, then the chain with stage 4's rewrite, as D6 did. Its price is
    not measured here.
- **TAKEN: (S)**, as a branch (internal, reversible). Reasons:
  1. O111's first product is memory safety with no functional spec (the brownfield brief's Limits). m2's new reach is the
     statement shape (a caller's contract as an x86 hypothesis), and (S) carries it.
  2. (S) costs the chain alone, 10–17 builds by §3.
  3. (V) stays open afterwards, as row 599 did for sum_copy.
- **What (S) gives up, from SX6:** G alone does not say WHAT is returned; the rewrite does.
- **What would show (S) wrong:** G needing a value fact among its arguments. In sumcopy_x86 it took none (SX2: the value entered
  only by the rewrite). Or `hzc` not being expressible at the x86 statement's level: it is a fact about the initial `from` region,
  which the loader's `CellsInR` already describes.
- **Afterwards (row 607, the 137th head):** (V) was taken too, and m2's value went through x86 on its exact boundary
  (RESULTS-M2-VALUE-1/-2). (S)'s "what would show it wrong" did not fire: the value entered by one rewrite.

## Addendum 2 (2026-12-02, the 137th head): row 608, the six programs' chains, runs per stage, by script
**Counted by NEW tools/s2b_stage_census.py** (rc 0; output logs/s2b-stage-census.out; `--rules` prints its whole judgement). It
reads bf-196..bf-345, each log's first line and its last `saltbuild EXIT=` line. 150 logs: 18 INFRA, 0 UNCLASSIFIED, 2 with no EXIT
line (withdrawn, counted in no column). The classes:
- a PROOF build is a build;
- a RED is an audit of a `Mut` file;
- a MEASUREMENT is any other audit.

**Second method, against §3's ranges (logs in a range):** strlcpy 15 + 1 withdrawn = 16; D6 10; adler 17 in bf-282..298, plus
bf-304 after it; sum_copy 16 + 1 withdrawn = 17; m2 14 for the chain + 10 for the value; crc32 47 + 12 INFRA = its 59. Every
range reproduces.

| stage | first proof build green | the programs that were not |
|---|---|---|
| 0a (T's cap-var term + probe) | 5 of 5 | (crc32's 0a is INFRA: RESULTS-T-CAPVAR) |
| 0b (the port) | 4 of 6 | crc32 (bf-200), sum_copy (bf-306) |
| 1 (typed) | 6 of 6 | |
| 2 (statics, env, transfer) | 6 of 6 | |
| **3 (SrcInRange)** | **2 of 6** | **crc32, strlcpy, sum_copy, m2** |
| 4 (x86) | 6 of 6 | |
| m2's value: V-L2, V-0b, V-2, V-4 | 4 of 4 | |

- **Logs per program:** crc32 47, strlcpy 15, D6 10, adler 18, sum_copy 16, m2 24. m2's 24 are its 14 for safety plus 10 for the
  value.
- **The costliest stage (most logs, refutes excluded):** stage 3 for crc32 (30), strlcpy (6) and m2 (6). sum_copy ties 0b and 3 (4
  each). For D6 (3) and adler (7, four of them profiles before the port) it is 0b.
- **The row's question, "stage 3 in four of six?": YES, as to first builds.** Four of six programs failed their first stage-3 build.
  Each failure was a BUDGET event (a heartbeat or deterministic timeout), never a false statement. **Three of the four were cured by
  a CUT; one was not:**
  - crc32's block 4 was cut (s4 + s4b; RESULTS-S2B-SRC-A SA2);
  - strlcpy's block 3 (s2R's succ case: a `simp` past 200,000 heartbeats, bf-262..264, the same site) was cut, spreading the copy
    trip over three declarations (RESULTS-STRLCPY-SRC SR3, SR5);
  - m2's default block timed out at its tenth step and was cut (bf-328/330; RESULTS-M2-SRC);
  - **sum_copy's y4R is the exception:** it elaborated, then its KERNEL check timed out (bf-314). The cure was the named fix F1 (the
    operand in the lemma's form), "not a cut and not a raise" (RESULTS-SUMCOPY-SRC SC5).
  - Of the two first-build greens, **adler's were green because its DO16 blocks 18 and 24 were CUT IN THE PIN** (four parts each,
    priced by probes bf-293..295; "a whole DO16 walk costs about twice the limit", RESULTS-ADLER-SRC). So adler's are planned cuts,
    not uncut blocks. D6's stage 3 was green with no cut.
- **Stages 1, 2 and 4 are mechanical:** 6 of 6 first builds green. Stage 4 has been one application of G since row 583.

### The next choice, written here
- **No seventh program from §2's list.** Its two remaining candidates, crc32_z_V1 and unescape_one_fixed, are near-copies of done
  programs, and §4's reason stands: they measure the same thing again. The allocator (route A, a heap) is still held by row 523's
  12-04 page.
- **Recommended next O111 item instead, P2, no Lean: a stage-3 CUT PLANNER.** A script reads a cap-var term's blocks. It flags each
  block whose in-block step count with free Int offsets crosses a threshold, and writes the cut points into the stage-3 pin. That
  makes stage 3's cost a pinned plan rather than a discovered red.
- **Its validation is retrospective and can fail.** The threshold is fixed BEFORE the run. The positives are the blocks that
  needed a cut: crc32 b4, strlcpy b3, adler b18 and b24 (cut by plan), and m2's default. The negatives are every other stage-3
  block of the six, proved whole in one declaration. At that one threshold the planner must flag every positive and no negative.
  - ⚠️ **Annotated 2026-12-02 by the 138th head (RESULTS-WEIGHTED-PLANNER, read 1): strlcpy b3 is a TRIP positive, not a block
    positive.** RESULTS-STRLCPY-SRC records that block 3 PASSES alone (bf-266/267). The budget was spent over the succ trip's
    blocks in one declaration, and the cure cut the TRIP (s2R0, s3R, s5R). The text above is kept as written.
  - sum_copy's b4 is OUT of the set: its failure was a kernel-form failure, which a step count is not meant to see. It is reported,
    not scored.
  - If no single threshold separates the two sets, step count is not the predictor. The finding is then that stage-3 cost needs
    a profile (tools/hb_profile.py), not a count.
- **Limits:** the classes are by file name, under the printed rules; a measurement is not a failure. The logs predate the census
  tool, so nothing here was pinned before it was counted. **This is a survey, not a scored census.**
