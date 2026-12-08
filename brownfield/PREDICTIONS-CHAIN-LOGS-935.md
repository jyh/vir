# PREDICTIONS-CHAIN-LOGS-935 — STATUS-vir row 935: chain_logs over bf-1..50
Pinned BEFORE tools/chain_logs.py declares these chains. No Lean, no rule change. The chains are the STATUS rows' own words
(rows 468-479 and 510-515: the logs each names) and the module each log's header built.

## The cut, declared at the pin
Row 935 names bf-1..50 (50 logs), the run uncovered_924 lists before chain 24's first log (`the probes through the proved
compiler`, bf-51). Every number has a log. Two chains, appended after chain 40, one per CAMPAIGN: the logs fall in two runs
of work two days apart, under two objectives, with no price page for either (so row 932's one-chain-per-figure rule does
not apply).
- **Chain 41, `the first-step spike (rows 468-479)`, span bf-1..25 (25), 2026-11-28 10:26-13:09:** the spike (BF1-BF9) and
  its hardening (no-stick, temporal, after_free, poison, the poisoned plants). Its one results file, RESULTS-SPIKE, was
  edited by every one of those rows' commits (12 commits, 75bac107 to 9715b6aa), so the chain has ONE stage: a second stage
  could only name the same file, and the earliest stage would own every log.
- **Chain 42, `T's layer and BF5 over it (rows 510-515)`, span bf-26..50 (25), 2026-11-30 20:26-23:49:** O111 plan items 2
  and 3, four stages in the order of their RESULTS adding commits (e70249d8 20:38 · 514a503c 23:26 · 98634520 23:39 ·
  2539d15d 23:49).

| chain | S | stage | files | predicted logs (the rows' words; the header) | n |
|---|---|---|---|---|---|
| 41 | 1 | the spike: BF1-BF9 and its hardening | RESULTS-SPIKE | 1..25 (row 468: bf-001, 002, 003, 009; 470: 009; 473: 010, 011; 474: 012, 013, 015..017, 023; 479: 024, 025; the commits name 004..008, 014, 018..022) | 25 |
| 42 | 1 | T emits the layer (rows 510-511) | PREDICTIONS-T-LAYER, RESULTS-T-LAYER | 26..29 (row 510: "bf-026 EXIT=1", "bf-027 EXIT=0", "bf-028"; 511: "bf-029"; Brownfield, Brownfield, TLLift ×2) | 4 |
| 42 | 2 | BF5 over the layer, G1-G4 (row 513) | RESULTS-TL-GREEN | 30..46 (G1 "2 builds", the row names none: Mop ×2; G2 "13 builds, bf-032..044": TLOps ×2, TLGreen ×9, TLGreen2 ×2; Add. 1 "bf-045", "bf-046": TLRefuteMut, TLRefute) | 17 |
| 42 | 3 | R2 dual (row 514) | RESULTS-R2-DUAL | 47..48 ("red bf-047", "green bf-048"; R2RefuteMut, R2Refute) | 2 |
| 42 | 4 | K-M3 over T (row 515) | RESULTS-KM3-T | 49..50 ("red bf-049", "green bf-050"; KM3Mut, KM3) | 2 |

**PREDICTIONS-T-LAYER joins chain 42's first stage, declared:** it is where the base build was recorded. Its one commit
(176754ab, 20:26) adds the page and logs/bf-026.log together, and its subject reads "the base read first: bf-026 EXIT=1 at
the merge". Row 932 left PREDICTIONS pages out because they predict; this one also records a build, as the PRICE pages row
926's rule admits do. It was pinned before bf-027 existed and never edited, so it can own no log past bf-026.
Left out, declared: PREDICTIONS-TL-GREEN, -R2-DUAL and -KM3-T (each pinned before its builds, no log added with it); the
spike's brief and its addenda (seat record, not in this tree); row 512 (a decision, no build).

## What is read before this pin, and what is BLIND (declared)
Read: STATUS rows 466-479 and 508-516 in full; the header module, last `saltbuild EXIT=` and adding commit of bf-001..050;
the adding commit of every top-level file added before 2026-12-01; every commit touching the six stage files, with subjects,
and the whole messages of 176754ab, fa21dbf5, e70249d8 and 75bac107; the log numbers every stage-file commit's message names
(RESULTS-SPIKE's 12 commits name bf-002..025, never bf-001); row932's stored outputs and scripts; a census of the stored
scripts that read the declared chains (below). **No stage file was opened and no citation census of bf-1..50 was run: the
in-span attribution (CL2, CL3) is BLIND.**
Known from the history, not from the files: RESULTS-TL-GREEN's Addendum 2 (6829eab7, 23:40) was written after R2-DUAL's
logs (bf-047 23:38, bf-048 23:39); RESULTS-KM3-T's Addendum 1 (f4dfc06d, 12-01 00:30) after bf-051 (TYPED-PROBE, chain 24).
No stage file was edited after 12-01 00:30, so none can cite bf-086 (12-01 03:17), bf-304 (12-02) or bf-1063..1066.

## The census of chain readers (before this pin)
Every stored reader takes a K and truncates to it: chain_logs (`--chains K`: the reported chains and OWNED BY), chain_logs_at
(`K` first: CHAINS[:K] in place, LATE filtered), census_928 (`--chains K`: `del C.CHAINS[K:]` before any read), uncovered_924
(`CHAINS = C.CHAINS[:K]`), headline_rows (`CHAINS[:k]` titles), forms_925 (a leading `--chains K`: `del C.CHAINS[K:]`;
extra_925 takes the same pin, and run_925 passes `$K`, `--chains 26`, to both), shim_929 (a leading P). score_922 keeps a typed list of its
own; score_928 reads `C.CHAINS` live as a span lookup by index (appending adds keys, it prints no count). Every stored run
calls each reader pinned: run_931 at 38, run_932 at 40 (its shim once at P = 40; score_932 and plants_932 read stored bytes).
`--late` without `chain_logs_at` reads spans over every declared chain, and no stored run calls it so. **No live count was
found: no stored run is predicted to move.** The check can still see one: the control (CL8) runs the shim with no P.
Chain 27 (`the block stepper`, bf-87..92) cites 5, 7 and 26 BEFORE its start (row932's late-40.out: its one LIMIT line;
census-932.out: `1 ·  3  5, 7, 26`). Under these chains those three lie in a declared span, so every reader run at 42 sees
them move from "no span" to "another span": the LIMIT line goes, the population drops 9 → 6, chain 27 reads `4 · 0`.
headline_rows: the lowest adding row in row932's output is 517, so no headline theorem's row is in 468-479 or 510-515.

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | `chain_logs --chains 42` | no REFUSED; 42 sections; **in chains 41-42's sections** no WIDE, REFUSED or OWNED BY line; with those two sections cut, byte-identical to row932/chain-logs-932.out |
| CL2 | chain 41 | **25 attributed, 0 UNCITED, 0 ABSENT**; one stage, 1..25 (BLIND) |
| CL3 | chain 42 | **25, 0, 0**; per stage 4 · 17 · 2 · 2: 26..29 · 30..46 · 47..48 · 49..50 (BLIND) |
| CL4 | selftests | chain_logs `SELFTEST PASS: 5 of 5 arms` with 42 chains; census_928 2 of 2 |
| CL5 | coverage (`uncovered_924 --chains 42`) | `uncovered_924: 42 chains; logs 1062 (bf-1..bf-1066); in a declared span 1056; in none 6: 86, 304, 1063..1066` |
| CL6 | headlines (`headline_rows --chains 42`) | byte-identical to row932/headline-rows.out |
| CL7 | census (`census_928 --chains 42`) | first line `census_928: 42 chains, 360 chain files;` … `, 10 in no span)`; population `6 distinct numbers … : 86, 304, 1063..1066`; chain 27 reads `4 ·  0`; chains 41 and 42 read `0` in no span; `cited by two or more chains: 0`; CONTROLS yes, rc 0. Chains 41-42's in-another-span counts and the total are NOT predicted (that is a citation census) |
| CL8 | CONTROL: `shim_929.py` with NO P, 42 chains declared | rc 0, `6 of 6 hold`; byte-identical to `shim_929.py 42`; each differs from row932/shim-932.out in exactly 4 lines (E1, E2 `K=40 … --chains 40` → 42; R1 `1..40` → `1..42`; R2 `K=41` → `K=43`, `1..40` → `1..42`) |
| CL9 | run_932 as stored, 42 chains declared | rc 0; 10 of 10 files byte-identical to row932's |
| CL10 | the stored runs (regen_935: regen_932's fourteen, then run_932) | the fourteen lines equal regen-932.out's (only row927's help.out and refusals.out differ, by the same diff), run_932 `same=10`, `regen_935: rc 0` |
| CL11 | mutants | no stored mutant output moves |
| CL12 | late (`chain_logs_at.py 42 --late --chains 42`) | the LATE block equals row932/late-40.out's but for 2 lines: `LIMIT the block stepper: 5, 7, 26` is gone, and the count line reads `6 logs taken in 3 chains; 0 numbers a LIMIT in 0 chains` |
| CL13 | the shim at 42 | `shim_929.py 42`: 6 of 6; E1-E2 K=42 IDENTICAL; R2 K=43 REFUSED `1..42` |

CL5's figures: 1006 + 50 in a span; 56 − 50 in none. CL7's 360: 354 distinct chain files at 40 chains + 6 new (none is in a
declared chain: `grep -c` over tools/chain_logs.py reads 0 for each); its 10: 13 − chain 27's 3, and the new chains cite
nothing in no span (the dates above).

## What would show this page wrong
- **The likeliest falsifier, named from the history:** RESULTS-SPIKE not citing bf-001. Row 468 names it; none of the
  file's 12 commit messages does. Then chain 41's span check REFUSES the whole run (CL1-CL3, CL5-CL7, CL12-CL13 fall with it).
- G1's two builds, bf-030 and bf-031: the row says "2 builds" and names neither, and no stage-file commit names them. If
  RESULTS-TL-GREEN does not cite them, they read UNCITED (CL3: 23 attributed, 2 UNCITED).
- The mirror case (rows 922 and 924): RESULTS-TL-GREEN's Addendum 2, written after bf-047/048, citing either; they move
  into chain 42's stage 2 (CL3 per stage 4 · 19 · 0 · 2; the span check reads only the first and last stages).
- bf-026 cited by neither stage-1 file (the span check refuses), or bf-027 cited only by RESULTS-TL-GREEN (it moves to stage 2).
- A WIDE line (a quoted census population) in any of the six files.

## LIMITS
The rows state their logs; the headers name a module; this page reads neither file's citations. All three are labels, not
provenance records. After these chains bf-86, 304 and 1063..1066 stay in no span (LATE). One chain per campaign is a choice
(declared above): read by row, the spike would be six chains over one file.
