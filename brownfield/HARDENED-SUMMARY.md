# HARDENED-SUMMARY — the hardened brownfield record, rows 735–750 (STATUS-vir row 751)

Written 2026-12-05 by the 180th vir head on local branch `brownfield-layer` at 23296ae, for the Monday non-author read (rows 723,
742). It adds no measurement: every figure is quoted from the RESULTS (or, for a pre-pin reading, PREDICTIONS) file named beside
it, and was located there by a search over those files' text, not recalled. Where a file states no rule for a failed prediction,
this page says so rather than supply one.

**What "hardened" means.** T (tools/llvm2s1.py) with `--poison-join` translates a read of a cell that may not hold a byte into a
statement whose else arm FAULTS. A hardened claim is therefore about a program that stops on such a read, and the proof must
show the read never happens on the claim's inputs. For each program below the hardened x86 theorem is its plain twin plus ONE
premise, `hbyte` (every cell of the read region holds a byte, 0 … 255), except sum_copy, whose plain claim already carries it.

## 1. The programs, through x86 and grounded
| row | program | hardened x86 theorem(s) | premise gained | statements | predictions held | logs | disclosed budgets (measured need) |
|---|---|---|---|---|---|---|---|
| 735 | c-ares 1.11.0 count | `cares_count_x86j_value` | `hbyte` | 5 (the price said 7; movechk probes take none) | 27 / 27 (KJ-0 … KJ-5) | 13, bf-493..505 (12 pinned, 1 diagnostic; price 10–16) | none |
| 738 | c-ares 1.12.0 writer (fixed) | `cares_fixed_x86j_value` | `hbyte` | — | 30 / 30 (FJ-0 … FJ-6) | 14, bf-507..520 | none |
| 738 | c-ares 1.11.0 writer | `cares_p1_x86j_value`, `cares_p1_x86j_value_tight` | `hbyte` | — | 27 / 27 (EJ-0 … EJ-5) | 13, bf-521..533 (both writers 27 against 23–41) | none |
| 739 | CVE-2016-5180 version theorem | `cares_versions_x86j` (+ closed `…_closedV`, main `…_mainV`) | `hbyte` + the four hardened programs | — | 17 / 17 (VJ-1 … VJ-4) | 6, bf-534..539 | none |
| 740 | grounding the 1.11.0 writer in the z + 2 room (hardened and plain) | `cares_p1_x86j_mainP`, `cares_p1_x86_mainP` | — | — | 5 / 5 (GP-1) | 3, bf-540..542 | none |
| 743 | sum_copy | `sumcopy_x86j` | **none**: the plain claim already makes every source cell a byte (SJ-3) | 2, and T's 16-store poison fill at entry | SJ-0 red, SJ-0b 4/4, SJ-1 5/5, SJ-2 red, SJ-2b 3/4, SJ-3 4/4 | 10, bf-543..552 (price 5–9) | none |
| 745 | sudo `unescape` D6 (1.9.5p2's fix) | `unesc_x86j` | `hbyte` | — | 19 / 21 (UJ-0 … UJ-3) | 10 (price 5–11) | SrcUj `y12R` 214,199 (UJ-2) |
| 745 | sudo p1 (1.9.5p1, vulnerable) | `unesc_p1_x86j_value` | `hbyte` | — | 13 / 14 (UPJ-0 … UPJ-2) | 9 (price 5–10) | SrcUpj `y9R` 203,091 (UPJ-1) |
| 745 | sudo version theorem | `unesc_x86j_vT`, `unesc_item5_x86j` | `hbyte` | — | 2 / 3 (VUJ-1) | (in the row's 32) | none |
| 745 | sudo m2 (the mutant) | `unesc_m2_x86j`, `unesc_m2_x86j_value` | `hbyte` | — | 14 / 14 (MJ-0 … MJ-2) | (in the row's 32) | none (`y8R` 190,531 needed none, MJ-1) |
| 745 | the sudo witnesses and main sides | X86WitUnj | — | — | 6 / 6 (WUJ-1) | row 745 whole: 32, bf-580..611 (price 25–45) | — |
| 746 | strlcpy | `strlcpy_x86j` | `hbyte` (every src cell) | 4 (LJ-0) | 23 / 24 (LJ-0 … LJ-3) | 11, bf-612..622 (price 6–10, re-measured 8–13) | SrcSvj `s3R` 236,109 (LJ-1) |
| 748 | zlib adler32_z | `adler_x86j` | `hbyte` | 35 (DESIGN-ADLER-HARDENED) | 25 / 26 (AJ-0 … AJ-3) | 13, bf-623..635 (design 10–21) | twelve: four L2 trips 264,759–274,150 (PREDICTIONS-HARDENED-AJ-0), eight stage-3 DO16 parts 227–303k (AJ-1) |
| 750 | zlib crc32_z | `crc32_x86j` | `hbyte` (buf only; the table's 32-bit reads take no statement) | 9 (DESIGN-CRC32-HARDENED) | 26 / 26 (CJ-0 … CJ-3) | 14, bf-636..649 (design 12–16) | four: `v4body` 203,270, `u4` 210,738 (PREDICTIONS-HARDENED-CJ-0); `s4b` 237,843, `s4` 313,034 (CJ-1) |

Every budget is `set_option maxHeartbeats 400000 in` on one declaration, at a need measured before its pin (elaboration alone,
tools/hb_dry_concat.py or a profile), disclosed in a comment beside it; none was raised past 400,000 and no declaration needed a
new cut beyond its plain twin's. **The hardened list** (HEADLINES-BROWNFIELD-X86-HARDENED.tsv, at be8624d): 16 theorems, 16
GROUNDED / 0 UNGROUNDED / 0 OPEN (CJ-3); the plain list 32 GROUNDED / 0 (row 744 took it there from 7 / 25: GS-1 … GS-5d).

## 2. The rows that carry no program
| row | what | held | logs |
|---|---|---|---|
| 736 | S2B/StepJ: `vrunVJ`/`vrunRSNJ` step a poison statement with no hand step (value side: the test closed from byte facts in context; in-range side: no fact) | 3 / 4 (RESULTS-STEPJ) | 3, bf-490.. |
| 737 | T's `--movechk-formed`: three escapes of a register-formed pointer probed; no corpus term changes | 7 / 7 (RESULTS-T-MOVEFORM) | 1, bf-506 |
| 741 | PRICE-HARDENED-NEXT (no Lean): the poison census per plain-only program | — | 0 |
| 744 | every PLAIN x86 headline grounded (the hardened list regenerated, 7 / 7) | GS-1 5/6, GS-2 4/5, GS-2b 4/5, GS-3 5/5, GS-4 5/5, GS-5 … 5d (crc32's witness: bf-574 red, bf-575 stopped at ~22 GB, bf-576 red, bf-577 green) | 27, bf-553..579 |
| 747, 749 | DESIGN-ADLER-HARDENED, DESIGN-CRC32-HARDENED (no Lean; each corrected a price's statement count: crc32 9, not 512) | — | 0 |

## 3. Every prediction that failed, and the rule its file drew
| file · id | what failed | the rule (as its file states it) |
|---|---|---|
| RESULTS-STEPJ · SJ1 | "green at its first build": one error, `srcR_iteB` unqualified (another namespace's); green at the second | none stated |
| SJ-0 · HS3 | three errors: the byte facts lacked the simp-normal form, and T also fills buf with −1 at entry (16 stores a one-line diff could not see) | compare a T body by TOKENS, per block, before pinning; give facts in both address forms (a seat card) |
| SJ-2 · SW2 | two errors: the jumps after the fill named the ENTRY store | none stated beyond the cause |
| SJ-2b · SX3 | ONE error as predicted, at :210:118, not :209:73 | an error site measured for one lemma does not transfer to another lemma of the same use shape |
| GS-1 · GS1 | false as written: a population defect in the pin (its objects half holds) | none stated |
| GS-2 · GG3 | red 3 aborted: `bytesSk_lt` written as one big decision | a seat card was indexed and not applied at write time |
| GS-2b · GB4 | figures and verdicts held; one column of two rows counted a red file's own applications | none stated |
| GS-5 · GV2 | crc32's first witness build red: maximum recursion depth at two declarations of a 256-insert map | (GS-5c) give heavy declarations the files' standing `maxRecDepth`, not irreducibility |
| GS-5c · GX2, GX5 | red again; and the pinned 10-minute stop clause was not executed (625 s) | none stated |
| GS-5d · GY3 | red 8 aborted at the audit's memory cap (EXIT=134), not a clean red | three failures avoidable: a docstring before `set_option … in`, a heavy decision without the standing options, a full-copy red above the audit cap |
| UJ-2 · HU15, HU17 | `y12R` over 200,000 at the first build (the pin's named risk); one log over the bound (the measurement) | the budget is a measurement, not a split |
| UPJ-1 · HP8 | ONE error at the first build: `Unknown identifier Γp.length`, a renamer miss | a token renamer must treat a dotted token as carrying the name it renames, and its stale check must search by pattern |
| VUJ-1 · HV2 | the placed error, and a heartbeat timeout at the declaration (a term-mode proof over a 1,141-token statement) | pin a term-mode red as "the placed error, and possibly a timeout", or make the red in a tactic-mode use |
| LJ-3 · HS6 | the no-edit check listed 1: the next row's tool commit sat inside the range | none stated (the range end was the defect) |
| AJ-2 · HC4 | the placed error, and a second: `unsolved goals` at the proof's `by` (the red sat inside `rw [(…).1] at h`) | a dropped argument inside a `rw` term costs TWO errors, inside `obtain`/`exact`/`refine` one; **held as a prediction on its second instance, CJ-2 HG5** |

## 4. What the record shows, and what it does not
- Across the ten programs the hardened claim is the plain claim plus one byte premise (sum_copy: none), as each program's
  RESULTS files state it (rows 746, 748 and 750 by a token diff of the statements); the cost is proof text (byte facts in
  context, stepper twins, hand walk counts) and heartbeats, not new hypotheses. (The list's 16th theorem,
  `cares_size_x86j_value`, is row 734's, before this range.)
- Every object of rows 746, 748 and 750 was green at its first build; the build failures above are in rows 736 and 743–745,
  and rows 746 and 748's two misses are a range (HS6) and a red's error count (HC4). Each later pin carries the rule drawn.
- It does not say the hardened programs are correct at any input other than the claims' own premises, nor that `--poison-join`
  is the only reasonable hardening; the plain claims remain as they were. Nothing in this range is pushed (row 523's hold).

**Note (2026-12-05, after row 754):** the hardened list's 16 above is its figure at be8624d; row 754 added the three `_of_gen` twins
(X86GenCSj, X86WitGenj): 19 GROUNDED / 0 at 1f7cb94 (RESULTS-HARDENED-GJ-1).

## ADDENDUM 1 (2026-12-05, 181st head; STATUS-vir row 758): rows 754–757, for the same Monday read
Every figure below is quoted from the file named beside it. All four rows close the gaps FIX-PACKET-AUDIT ranked (gap 1: row
755; gap 2: row 756; gaps 3–4: row 757) or the gap HARDENED-CENSUS found (row 754). Each proof was GENERATED from its plain
twin by a tool that checks the derivation; the tools are the first thing to read.

| row | what | the record | builds | the red |
|---|---|---|---|---|
| 754 | the hardened `_of_gen` twins: `crc32_x86j_of_gen`, `strlcpy_x86j_of_gen`, `unesc_x86j_of_gen` "state their hardened x86 theorems byte for byte and are each ONE application of G and ONE rewrite" | RESULTS-HARDENED-GJ-1, 5 of 5 HOLD; list "19 GROUNDED, 0 UNGROUNDED" | 2 (bf-650, bf-651) | "ONE error, at :50:39" |
| 755 | the hardened fault witnesses `p1_refuted_j`, `p1_refuted_V1j`, `p1_refuted_V2j`: both bugs stick "at the plain refutations' own probes, a few steps later (667 against 622; 209 and 297 against 182 and 252)" | RESULTS-HARDENED-RJ-1, 5 of 5 HOLD | 3 (bf-652 … bf-654) | "ONE error, at :28:2" |
| 756 | hardened L2 item 5: `cares_item5_j`, `cares_versions_j`, `unesc_item5_j`, each "its plain twin plus `hbyte`" | RESULTS-HARDENED-IJ-1, 4 of 4 HOLD | 2 (bf-655, bf-656) | "ONE error, at :50:3" |
| 757 | the hunk map: packets/HUNK-LOCS.md, every hunk line to T's blocks through the extraction files and the .ll debug locations | tools/hunk_locs.py `--selftest` "8/8"; FIX-PACKET-AUDIT ADDENDUM 3 | none (no Lean) | six red arms in the selftest |

**Read first (generators before outputs):** tools/mk_x86_of_gen_j.py (754: the token map ALIGNED from the plain/hardened files,
`hbyte` at the hardened calls' bracket-aware argument count); tools/mk_refute_j.py (755: the plain refutations over the hardened
`_mcj` terms, T's flags derived by reprint); tools/mk_item5_j.py (756: the term map aligned from the seven plain/hardened value
statements, each hardened shape checked = plain + a LAST `hbyte`, and a reverse map); tools/hunk_locs.py (757: the diff
regenerated from the upstream blobs, the `!DIFile` MD5 check, T's own parser).

**Failed predictions in this range: none** (14 of 14 HOLD across GJ-1, RJ-1, IJ-1). What went wrong before a pin, each in its
file: GJ-1, "the first cut counted only bare tokens and refused strlcpy's `(by omega)`/`⟨…⟩` calls"; IJ-1, the pre-pin
open_census found ONE collision (a named open copied from the plain file, unused in the twin), cut before the pin.
**A record error this range found:** packets/PACKETS.md (row 757's first half) said the c-ares diff has "one hunk"; the hunk map
found FOUR (corrected and marked there; FIX-PACKET-AUDIT ADDENDUM 3). Nothing in this range is pushed (row 523's hold).

**Note (after rows 759–760, the same head):** row 759 fixed tools/open_census.py (a wrapped named open was read as whole opens;
red first, `--selftest` "4/4"); row 760 built `p1_value_needs_domain_j`: over the hardened cap-var instance the no-bug clause is
still necessary, RESULTS-HARDENED-NJ-1 "4 of 4 HOLD", the red "ONE error, at :55:2", 3 logs (bf-657 probe, bf-658, bf-659).
Its generator tools/mk_needs_domain_j.py joins the read list after mk_item5_j.py. With it, 18 of 18 predictions HOLD in rows 754–760.
