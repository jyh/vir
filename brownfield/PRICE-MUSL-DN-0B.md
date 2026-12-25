# PRICE-MUSL-DN-0B — the stages after 0a for musl `__dn_expand` (STATUS-vir row 839; PRICE-MUSL-DNEXPAND §4 steps 3–4)

Written 2026-12-06 by the 206th vir head on local branch `brownfield-layer`, after stage 0a (RESULTS-DN-0A: both hardened terms
elaborate and pass the compiler's source-side checks at the first build). **No Lean; nothing here is a prediction.** §1 is
measured; every log figure is an ESTIMATE. **Every result this prices names B1's ASSUMED contract: under `--one-region
base:end,src` the parameters `end` and `src` point INTO base's region and enter as Int offsets; the caller guarantees 0 ≤ each
offset ≤ base's length. T checks none of it.** Both terms are musl's text under D1.

## 1. Measured
- **No twin.** Every program proved so far is a different function (crc32, adler32, strlcpy, sum_copy, sudo's unescape and its
  W twin, c-ares count/encode/size and the whole of ares_create_query). Musl's C has one outer walk (labels and compression
  pointers; v1.1.2 adds the iteration counter `i`) and one inner byte copy, `while (--j) *dest++ = *++p;`. So no stage is a port
  of a proven function under a slot map, as sudo's 0B was (PRICE-UNESC-W-0B §1). Candidate templates for the inner copy are
  strlcpy's pre-decrement copy and the encoders' label copy; neither has been token-diffed against musl's (a stage's own pin).
  [MEASURED since, ADDENDUM 1: b22 is strlcpy's b3 under a derived map, 2 differing steps per arm.]
- **Stage-3 size, by tools/weighted_planner.py --price** (both terms registered in cut_planner.EXTRA as `dn_v1_j`, `dn_v2_j`;
  outputs object-MUSL/price-839-dn_v{1,2}_j.out; its CP1 subject control reads both TL files IDENTICAL; its selftest W7 now checks
  their joined count against the Lean text, and passes; cut_planner's selftest and scored run are byte-identical before and after
  the registration):

  | term | blocks | WALKED sum | max | FLAGGED (WALKED ≥ θ) | declarations ≥ |
  |---|---|---|---|---|---|
  | dn_v2_j (v1.1.2) | 32 | 1,792,140 | 240,132 (b23 while.end) | 3: b11 if.end11, b22 while.body, b23 while.end | 35 |
  | dn_v1_j (v1.1.1) | 28 | 1,642,483 | 240,132 (b21 while.end) | 3: b9 if.end9, b20 while.body, b21 while.end | 31 |
  | unesc_w_fixed_j (the W twin, for scale) | 29 | 2,327,510 | 305,746 | 1 | 30 |
  | cares_whole_j (for scale) | 56 | 4,765,578 | 599,593 | 2 | 60 |

  v1.1.2's term is 0.77× the W twin's and 0.38× the c-ares whole's. The three flagged blocks are the copy loop's body and exit
  (b22, b23) and b11 `if.end11`, the pointer branch's offset `j = ((p[0] & 0x3f) << 8) | p[1]` (C line 13, by the block's
  `!dbg` locations); 14 joined letEs in 7 blocks (movechk probes and poison joins). The planner's LIMITS ride with
  these figures (the weights are vstepRSN's on plain m2; the J stepper is unprofiled).
- **The overflow, at a closed instance.** Under the hardened term, v1.1.1 at census case T1 (two labels, 8 bytes out, space 4)
  is STUCK at a LOAD fault at DEST+4 (movechk's probe, one step before the native WRITE at DEST+4); v1.1.2 at T1 returns -1
  (dn-t-agree-838-hardened.out). This is RefuteUnescW's shape: a closed run stuck at a fault, then `refute_of_stuck_e`.
- **The hang is a CYCLE of T's term** (object-MUSL/dn_cycle.py: T loaded with one hook line at interp's `app`, the configuration
  keyed by callee, argument, heap, regions and continuation): **each of v1.1.1's 13 native HANGs repeats a configuration, 0
  mismatches** (dn-cycle-839-v1-rerun.out): from its first visit at step 106 to 480, the run repeats after **6 apps** (124 steps
  ×4, 127 steps ×9). v1.1.2 has no cycle (RET/DONE 611). Control `--mutant-nohook`: all 13 HANGs read FUEL, rc 1
  (dn-cycle-839-control-nohook.out). LIMIT: a cycle of T's Python interpreter, not of Lean's run₂ on the lifted term.
- **FINDING, the native census's HANG rule:** dn_census.py reads HANG on a 1 s wall-clock timeout (:53). Under load (load average
  43 at the time) a slow ASan report reads HANG: the first dn_cycle run read v1's T1 and P051 as native HANG (T: STUCK at the
  fault, as in every other run; dn-cycle-839.out, kept as it ran), the control read one more such case; the re-run read 0.
  Every committed census and agreement figure so far shows ASAN 4 · HANG 13 on v1, and each HANG matched T's fuel or cycle, so
  no recorded count is wrong; the rule can misread. Row 840.
- **FINDING, the hang is not a refutation.** `Triple` (l2/VIRL2/Logic.lean:52) is fault-freedom plus PARTIAL correctness. From
  T2's store v1.1.1 never faults and never reaches `ret`, so it satisfies EVERY triple whose precondition that store meets.
  PRICE-MUSL-DNEXPAND §4 step 4's "the hang's refutation by a cycle" cannot be a Triple refutation; it is a divergence theorem
  outside Triple: from the store, no `Steps₂` reaches a `ret` (and none a fault). Its parts exist: `run₂_steps`
  (l2/VIRL2/Step2.lean:75), `step₂_det` (compiler/VIRC/Converse.lean:42); the cycle lemma (a periodic `run₂` that visits no
  `ret` in one period never reaches one) is new. ADDENDUM 4 there, and the sentence's copies, are annotated in the same commit.

## 2. The stages, in order (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| R | v1.1.1 refuted at T1 (RefuteUnescW's form, two regions instead of four: base holds T1's message, dest 4 bytes): the closed run STUCK at the DEST+4 probe, `refute_of_stuck_e`; v1.1.2 FINISHES from the same store with -1. The generator in tools/mk_unesc_w_wit.py's form | 1–3 |
| H | v1.1.1 DIVERGES at T2 (a pointer to itself): the generic cycle lemma (from `step₂_det` and `run₂_steps`), then the closed instance (`run₂ (k + m) c₀ = run₂ k c₀` and no `ret` in the period, by `decide +kernel`; Lean's k and m measured at the stage, T's are 106 and 6 apps); v1.1.2 returns -1 there. The lemma's form is UNMEASURED | 2–5 |
| S1 | v1.1.2's state skeleton (slots read from T's layout), the spec (the dotted name NUL-ended in dest and the compressed length, or -1; with v1.1.2's own iteration bound, so BOUND and CLAMP are the spec's), the pre-condition (B1 stated: base a region of length n ≥ end, 0 ≤ src ≤ end; dest a region of `space` bytes) and the post-condition | 2–4 |
| S2 | the inner copy loop (b21–b23 of v1.1.2), its invariant over dest and p; b22 and b23 are FLAGGED, each ≥ 2 declarations | 4–10 [4: ADD. 1] |
| S3 | the outer walk: the pointer branch (its offset block b11 `if.end11` FLAGGED), the label branch and its room check, the terminator, the counter's exit | 4–10 |
| S4 | the claim, assembled against the spec, with a witness per published theorem | 1–4 |
| **R + H + S1–S4** | | **14–36** [14–30: ADD. 1] |

PRICE-MUSL-DNEXPAND §4 priced steps 3–4 at 6–10 + 15–30 = 21–40 plus the unpriced cycle; this page prices the same work at
14–36 with the cycle in it (H) [14–30, ADDENDUM 1: the copy LOOP is a near-port of strlcpy's, though the function has no
twin], because no S2B port is possible (§1) and the typing stage folds into S1–S4 as in the W twin.
x86 follows (PRICE-MUSL-DNEXPAND §4 step 5: the W twin took 21 logs).
[⚠️ ADDENDUM 2: the typing stage did NOT fold into S1–S4 (no typed lift was built in R–S4), and it did not in the W twin either:
W's typing was S12 (row 825), inside its x86 chain of 37 logs, not 21. PRICE-MUSL-DN-X86 prices S12 and stage 3 with x86.]

## 3. The recommendation
**R first (the CVE in Lean, and the cheapest), then H (it decides whether the cycle lemma is small), then S1–S4.** R and H are
closed-instance results that need no spec and no invariant. Each step gets its own predictions file before its first build.

## What would show this price wrong
- Lean's run₂ on the lifted term not repeating a configuration where T's interpreter does (the lifted term's state carries
  more than T's: then H needs a measure on the cycle's projection, and moves to its top).
- A template token diff (strlcpy's copy against b21–b23) finding the copy loop a near-port: S2 then moves to its low end.
  [FIRED, ADDENDUM 1: S2 at 4 logs; the sum 14–30.]
- A FLAGGED block that needs more than its planner floor (the J stepper's weights are unmeasured).

## ADDENDUM 1 (2026-12-06, the 208th vir head, row 843's first step, no Lean): the template question MEASURED, and it moves S2
§1 left open whether musl's inner copy is a near-port of a proved copy. New instrument **tools/block_armdiff.py** compares two
blocks ARM BY ARM under a slot map it DERIVES from the blocks (shape-equal lines, slots paired by position; a slot pairing two
ways refuses), bound names numbered per arm, each jump read as its target tag plus the slots it changes. `--selftest` 7 of 7;
three backward mutants each red at their predicted arms (the two-way refusal removed: A4; a changed slot's index left unmapped:
A5; names printed bare: A5, A6). Output object-MUSL/armdiff-843.out. Its LIMITS ride with every verdict: arms are paired by
similarity, the map covers only slots on shape-equal lines, and an equal step is equal text, not an equivalence.
- A whole-block token ratio cannot answer the question: b22 against strlcpy's b3 reads 0.49, because each jump rebuilds the
  whole state tuple (16 slots after the tag against 8).
- **b22 (`*dest++ = *++p`) IS strlcpy's while.body (b3) under a derived map** (18 slot pairs: p→src, dest→dst, base's region→
  src's, dest's region→dst's). Each of b22's 4 arms differs from its strlcpy arm in exactly 2 steps (8 over 4 arms):
  - the source read is at `p + 1` where strlcpy reads `src` (pre-increment against post-increment);
  - the tail: musl jumps back to the condition b21, where strlcpy first tests the byte for NUL (`sext`, `cmp eq 0`, `ite`) and
    jumps to b4 or b5.
  - Every other step is identical text under the map: the source probe, the poison join, the byte's `ofInt 8`, the dest probe,
    the store, both pointer increments. So are the loads and stores: 7 and 4 in each.
- b21 (`--j`) against strlcpy's b2: the same four steps (decrement, `eq 0`, `ite`, jump), one op different: musl's `j - 1` is a
  CHECKED signed 32-bit add (`addNsw`), strlcpy's a wrapping 64-bit add. The map is empty (no shape-equal line carries a slot);
  by reading, j is slot 6 against nleft's slot 3.
- The c-ares encoders' label copy (`*q++ = *p`, cares_encode_fixed b25) is the FARTHER template: 27 differing steps over 4
  arms. It has no source probe (one outer arm, not two), because its pointer moves in for.inc54.
- v1.1.1's copy body (b20) against v1.1.2's b22: each arm differs in ONE step, its jump, and only in the target tag (19 against
  21; selftest A5). The copy loop is the same code in both releases.
- b23 (`*dest++ = *++p ? '.' : 0`) against b22: the tool REFUSES (x.12 pairs two ways): the regions' `letE … := {ret x.?}` lines
  have one shape for either region. By reading the skeleton, b23 is b22's arm with the ternary inserted (`zext`, `cmp`, two
  selects, `trunc`) and a jump to b27.
- **"What would show this price wrong" bullet 2 FIRED:** the copy loop is a near-port of strlcpy's (proved through stage 3,
  cut_planner row 790). **S2 moves to its low end, 4 logs**, and its design starts from strlcpy's hardened block-3 lemmas under
  this map, with three edits: the `+ 1` read offset, the dropped NUL tail, and the 32-bit checked counter. b23 is not ported; it
  is b22 plus the ternary. §2's sum becomes 14–30.

## ADDENDUM 2 (2026-12-06, the 213th vir head, row 847: PRICE-MUSL-DN-X86, no Lean)
§2's closing lines said "the typing stage folds into S1–S4 as in the W twin" and "the W twin took 21 logs". Both are wrong as
prices. R–S4 (21 logs, RESULTS-DN-S4) proved the claim over T's untyped L2 term and built no typed lift (0 files under
Brownfield/S2B name DN); W's typed lift was its S12 (row 825), the first stage of its x86 chain, which ran rows 825–831 in 37
logs (21 counts rows 828, 830 and 831 only). PRICE-MUSL-DN-X86 prices S12, stage 3, X1/X2, the witness and the walk at 21–46.
