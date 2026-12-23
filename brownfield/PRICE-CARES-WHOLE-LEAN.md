# PRICE-CARES-WHOLE-LEAN — the Lean chain for the whole of c-ares `ares_create_query`, priced from T's accepted term (STATUS-vir row 787 step 4)

Written 2026-12-06 by the 185th vir head on local branch `brownfield-layer`. **No Lean was run and nothing here is a prediction.**
§1 is measured, from committed artifacts by committed tools. §2 is measured from the logs of the earlier chains. Every figure in
§3 is an ESTIMATE, marked so, read from §2.

## 1. Measured: stage 3 of the accepted term (80d0fa4)
- **Two terms are registered for pricing** in `tools/cut_planner.py`'s new `EXTRA` list. Pricing only: the list is in none of
  PREDICTIONS-CUT-PLANNER's sets, and the scored runs never read it, so `logs/weighted-planner.out` and `logs/cut-planner.out`
  are byte-identical (`cmp` 0). Each term has a committed TL file that the subject control CP1 reads byte for byte:
  - `cares_whole`: T's accepting flags from row 788 (`--layer --no-default --cap-var --heap-cap --out-tag --gep-chain`), in
    `Brownfield/TL_cares_whole_cv.lean` (246,755 B).
  - `cares_whole_j`: the same plus the hardened intake flags of PREDICTIONS-HARDENED-KJ-0's recipe (`--movechk --poison-join`),
    in `Brownfield/TL_cares_whole_mcvj.lean` (323,692 B). T accepts it, 56 blocks.
  - **Its agreement with the C: HOLDS** (`tools/cares_whole_interp.py OUTDIR --hardened`, logs/cares-whole-interp-hardened.out).
    T's interp on the hardened term agrees with the native VERBATIM C on 21,884 of 21,884 cases (return code, `*bufp` tag,
    `*buflenp`, every buffer byte), and the planted IR mutant disagrees on 14,056. So the probes and poison tests add no
    disagreement on cares_native's population. LIMIT: T's interpreter, not the Lean semantics.
- **Stage 3 (SrcInRange), per block:** `python3 -I tools/weighted_planner.py --price cares_whole[_j]`, logged in
  `logs/weighted-planner-price-cares_whole{,_j}.out`. The weights are bf-346's, θ = 200,000 heartbeats per declaration. There are
  two readings, because the pinned rules never walk the bound code of a joined `letE` (row 558's form):
  - PINNED prices a joined `letE` at its condition's prims.
  - WALKED applies the same rules inside the bound code (ret leaves 0, the binding at W(letE, 0)).
  - **Neither reading bounds the other.** A joined `select` whose condition is a bare `not` is SPLIT under WALKED and costs less
    (b4 in both terms: PINNED 50,294, WALKED 33,398). A joined probe behind a decided 3-prim guard costs more: the hardened
    b46's four joined probes add 160,058 under WALKED (599,593 against PINNED's 439,535; the block has no other joined node).

| term | reading | sum (heartbeats) | flagged (≥ θ) | declarations ≥ |
|---|---|---|---|---|
| cares_whole | PINNED | 1,918,628 | b46 256,880 · b51 236,454 | 58 |
| cares_whole | WALKED | 2,369,094 | b46 416,938 · b51 396,512 | 59 |
| cares_whole_j | PINNED | 3,581,396 | b46 439,535 · b51 419,109 | 60 |
| cares_whole_j | WALKED | 4,765,578 | b46 599,593 · b51 579,167 | 60 |

- **The same two blocks are flagged under all four, and no other block is.** By the IR's own `!dbg` lines:
  - b46 `while.end` (C :212–:219): the root label, the question's type and class, `q += QFIXEDSZ`, the `max_udp_size` test.
  - b51 `for.end145` (:223–:227): the OPT record's `q++`, its type and class, `q += EDNSFIXEDSZ-1`.
  - Both are runs of byte stores through the moving `q` (the DNS_*_SET macros), with 2 joined probes in each block of the
    plain term and 4 in the hardened. The other 54 blocks each fit one declaration under every reading.
- **At risk, between 150,000 and θ under WALKED:** b13 `if.end33` 196,279 and b14 `if.then38` 183,355 in both terms (C
  :164–:168, the header's QDCOUNT and ARCOUNT stores), and in the hardened term also b10 163,311 and b40 162,585.
- **The limits ride on the log's verdict lines:**
  - 12 (plain) and 34 (hardened) joined `letE`, none of them measured;
  - the cost is per BLOCK, so a declaration that walks a trip of blocks sums them;
  - the weights are vstepRSN's on plain m2, and this program has no Src file, so its stepper is unread;
  - the kernel is unseen.
- **The tool's own check:** `--selftest` W1–W7, written first and red (6 of 7; W6, the unchanged scored run, is a control).
  Seven backward mutants on a symlinked mirror each red their own arm alone.

## 2. Measured: what the earlier chains cost (`tools/s2b_stage_census.py` at 80d0fa4; logs per stage)
The table is derived by script from the census's printed rows; each row's sum equals the census TOTAL. T's block counts come
from T's ACCEPTED line, and from logs/cut-planner.out for adler and crc32.

| program | T blocks | 0a | 0b | 1 | 2 | 3 | 4 | logs |
|---|---|---|---|---|---|---|---|---|
| cares_sz (size, fixed) | 4 | 1 | 4 proof · 7 logs | 1 | 2 | 1 | 8 | 23 (incl. extra 3) |
| cares_cnt (count, 1.11.0) | 11 | 1 | 3 proof · 8 logs | 1 | 2 | 1 | 2 | 16 (incl. extra 1) |
| cares_fix (writer, 1.12.0) | 33 | 1 | 6 proof · 12 logs | 1 | 2 | 2 | 2 | 20 |
| cares_enc (writer, 1.11.0) | 33 | 1 | 4 proof · 8 logs | 1 | 2 | 1 | 12 | 25 |
| adler | 31 | 1 | 2 proof · 9 logs | 1 | 3 | 7 | 5 | 26 |
| crc32 | 10 | – | 3 proof · 5 logs | 1 | 7 | 35 | 7 | 58 (incl. refute 3) |

- **adler is the stage-3 precedent:** it had two blocks flagged at almost the same PINNED cost (b18 235,894, b24 236,591;
  RESULTS-WEIGHTED-PLANNER WP2), and its stage 3 took 7 logs.
- **crc32's 35 stage-3 logs** were the first S2B chain, and its b4 was modelled at 1.5M (an extrapolation at p ≥ 4; the cares
  terms have 0 steps at p ≥ 4).
- **What every c-ares row leaves out:** each chain began from a value proof that already existed in another form.
  - cares_sz and cares_cnt began from row 709's L2 value files (the census's `extra`).
  - Both writers' 0b files were GENERATED: GreenCaresEncCv from GreenCaresP1, GreenCaresFixedCv from GreenCaresSafe.
  - So the 0b column prices a re-aimed proof. The whole function has no prior proof and no spec.

## 3. The price (ESTIMATES; the hardened term is the subject, since all 23 x86 headline theorems are hardened)
**The shape:** the whole function is the 33-block writer plus 23 new blocks. The writer is `cares_encode`, cares-1_11_0
:155–:192, which extract_cares.py records as identical in both versions up to `free (buf)`. The new blocks are the strlen loop
(W4), the header memset loop and its stores (W6), the "." test (W5), the question, the OPT memset loop and record, the 255-byte
check, and the two out-parameters. That makes SIX loops, by T's loop-header labels: four at top level (strlen, both memsets,
the label loop) and two inside the label loop. The writer's per-block proofs exist (GreenCaresEncCv/CvJ), at another slot
layout: here every slot moves.

| stage | what | logs |
|---|---|---|
| SPEC (new) | the function's VALUE as a Lean definition: the DNS query bytes (header with id, rd, QDCOUNT and ARCOUNT; the encoded name; type and class; the OPT record when `max_udp_size ≠ 0`), the return code (0 or EBADNAME), `*buflenp`, and `*bufp`'s tag. Tied to the C first by a Python mirror against the native census (the RESULTS-ORACLE method), then by `example`s | 2–5 |
| 0a | the TL file (DONE, 80d0fa4) + the entry probe (wfB, fnOk) | 1–2 |
| 0b | the value triple over 56 blocks and 6 loop invariants. The writer's lemmas need porting to the new layout by a generator (the A1/B1 method, rows 765–771, with a slot map instead of one changed block). THE RISK | 8–25 |
| 1, 2 | typed; statics, env, transfer (re-aimed generators) | 3–6 |
| 3 | SrcInRange: 54 blocks by the stepper, b46 and b51 cut into ≥ 3 declarations each; b13 and b14 at risk | 7–15 |
| 4 | the x86 application, closed witness, main side | 4–10 |
| **total** | | **25–63** |

That is roughly one to three times an extracted c-ares program (16–25 logs). The spread is 0b's.

## 4. Order, and the recommendation
1. **WALKED retro-check (no Lean): DONE the same head, RESULTS-WALKED-RETRO (row 790).**
   - Near θ, with two joined `letE`, WALKED ran +1% to +11% against the record's measured heartbeats, and PINNED −9% to −16%.
     PINNED is on the wrong side of the line for three blocks that crossed 200k.
   - With 16 joined in a block (adler), WALKED overprices by 28–70%.
   - b46 and b51 stay flagged under both readings, at least twice θ. Nothing in §3 moves.
   - Was: register the proved hardened programs and read each stage-3 record against WALKED and PINNED.
2. **SPEC + oracle (no Lean beyond the definition's own build):** the Python mirror must agree with the native C on
   cares_native's 21,884 cases before the Lean definition is written from it.
3. **0a, then 0b with predictions pinned first**, one stage at a time, each stage priced from the one before (the row 722 form).

**What this price would NOT claim**, wherever it is cited: route H's trust (a fresh region of the size asked, the NULL path
outside the contract, no use-after-free check: PRICE-CARES-WHOLE); W4–W6 are source deviations checked natively, not proved; T's
translation is trusted as T is (PRICE-T-TRUST).

## What would show this price wrong
- A stage-3 file for b46 or b51 green in one declaration, or any other block red at its first build: the per-block model is the
  only basis for §3's stage-3 row.
- The writer's lemmas not porting by generator (a block whose proof depends on its slot positions beyond renaming), which would
  move 0b toward its top.
- The SPEC's mirror disagreeing with the native C on any case: then the spec, not the chain, is the first work.
