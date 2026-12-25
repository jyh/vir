# PREDICTIONS-CHAIN-LOGS-932 — STATUS-vir row 932: chain_logs over bf-995..1020
Pinned BEFORE tools/chain_logs.py declares these chains. No Lean, no rule change. The chains are the STATUS rows' own words
(rows 859-862: the logs each names) and the module each log's header built.

## The cut, declared at the pin
Row 932 names bf-995..1020 (26 logs), the run uncovered_924 lists between musl v1.1.2's last log (chain 1, bf-994) and musl
M2's first (chain 2, bf-1021). Every number has a log. Two chains, appended after chain 38 in log order, one per STATEMENT
PRICED: PRICE-MUSL-ITEM5 (row 859) priced (b) the total statement `dn_total` through a TripleH twin, 5-11 builds (row 862),
and (a) part 5 total on its domain against that twin, 11-21 builds (row 860), so each chain is one of the price's two
figures. Their spans meet no older span: no OWNED BY line is predicted in their sections.

**Chain 39, `musl dn_total, the TripleH twin (row 862)`, span bf-995..1007 (13):**

| S | stage | files | predicted logs (the row's words; the header) | n |
|---|---|---|---|---|
| 1 | H1 probe | PRICE-MUSL-ITEM5, RESULTS-TRIPLEH-PROBE | 995..996 (the probe's two commits; TripleH, TripleHRed) | 2 |
| 2 | H1 whole | RESULTS-TRIPLEH-H1 | 997..999 ("bf-997 green, reds bf-998/999"; TripleH, TripleHRedBack, TripleHRedMacro) | 3 |
| 3 | H2 DnClaim against TripleH | RESULTS-TRIPLEH-H2 | 1000..1003 ("bf-1000 green", "reds bf-1001 … bf-1002", "control bf-1003"; GreenDnJH4, GreenDnJHRedRule, -RedShadow, -ShadowCtl) | 4 |
| 4 | H3 dn_total | RESULTS-TRIPLEH-H3 | 1004..1007 ("bf-1004 green", "reds bf-1005 … bf-1006 … bf-1007"; DnTotal, DnTotalRedPlain, -RedValue, -RedHang) | 4 |

**Chain 40, `musl item 5 at L2, total on its domain (row 860)`, span bf-1008..1020 (13):**

| S | stage | files | predicted logs (the row's words; the header) | n |
|---|---|---|---|---|
| 1 | P5a walk1 and the domain | RESULTS-MUSL-ITEM5-P5A | 1008..1010 (the row names none; P5a's commits name bf-1008; DnSpec1, DnSpec1Red, DnSpec1MutV1Room) | 3 |
| 2 | P5b the spec relation | RESULTS-MUSL-ITEM5-P5B | 1011..1012 ("bf-1011", "Controls bf-1012"; DnRel1, DnRel1Red) | 2 |
| 3 | P5c v1.1.1's value | RESULTS-MUSL-ITEM5-P5C | 1013..1016 ("bf-1013 a parse error", "bf-1014/bf-1015", "controls bf-1016"; GreenDn1H ×2, GreenDn1H2, Dn1CRed) | 4 |
| 4 | P5d dn_item5 | RESULTS-MUSL-ITEM5-P5D | 1017..1018 ("bf-1017", "controls bf-1018"; DnItem5, DnItem5Red) | 2 |
| 5 | P5e each clause necessary | RESULTS-MUSL-ITEM5-P5E | 1019..1020 ("bf-1019", "controls bf-1020"; DnItem5Nec, DnItem5NecRed) | 2 |

Stage order is the order of work: the RESULTS adding commits (3298bfea 01:52 · 17f1cb2b 02:08 · 10a5e0f9 02:25 · 6e606337
02:39 · f32912fb 03:08 · 0471c76d 03:28 · e44319db 03:53 · 28385e41 04:08 · 062309eb 04:32, 12-07) and the logs agree.
PRICE-MUSL-ITEM5 (4e4d5161, 01:39) joins the first stage it prices (row 926's rule; chain 36's PRICE-BROWNFIELD-X86-WITNESS
is the precedent): (b) was recommended FIRST, so chain 39's H1 probe. It is in no other chain. Chain 40's first stage is
P5a's RESULTS alone.
Left out, declared: row 861's DESIGN-MUSL-AGENT-FIX (M2's design, no build; M2 is chain 2, which starts at row 863); the
nine PREDICTIONS pages of rows 860 and 862; packets/PACKETS.md (row 859, not top-level).

## What is read before this pin, and what is BLIND (declared)
Read: STATUS rows 852-866 in full; the header module and last `saltbuild EXIT=` of bf-990..1024; the adding commit of every
top-level file added between 9a890543 (row 859) and 2fd911eb (row 860 P5e's pin), with each commit's subject; every commit
touching the ten stage files, with subjects, and 9d413703's whole message (below); row931's stored outputs and scripts; a
census of the stored scripts that read the declared chains (below). **No stage file was opened and no citation census of
bf-995..1020 was run: the in-span attribution (CL2, CL3) is BLIND.**
Known from the history, not from the files: three stage files were edited after their own stage. 9d413703 (12-07 04:08, row
860 P5d's scoring) added dated ADDENDUM lines to PRICE-MUSL-ITEM5 (4 lines), RESULTS-MUSL-ITEM5-P5B (4) and -P5C (3): "where
the plan named a step P5d did not take" (rewriting with dnSpec1_dom_unique). Whether those lines name a P5d log is not read.
f4652d6f (01:42, row 862's price ADDENDUM 1) is before bf-995.

## The census of chain readers (before this pin)
The stored scripts that read `CHAINS`: chain_logs, chain_logs_at, headline_rows (each `--chains K`), uncovered_924,
census_928, forms_925, extra_925 (each `--chains K` / `$K` in their run scripts), score_922 (a typed list of its own, not the
tool's), score_928 (reads `C.CHAINS` live, as a span lookup by chain index: appending adds keys, it prints no count),
shim_929 (a leading P), run_929 and run_930 (both shim calls pinned since row 931). Every printing reader in every
stored run takes a K; row 931's own run_931 calls each reader at 38 and the shim once at P = 38. The stored mutant scripts
(rows 918, 920, 924, 927, 928) name no `CHAINS`; row928_mutants runs `--late` over every declared chain, and the selftest
arms L3-L5 read every declared chain file, so a new chain file can reach a mutant's red set (CL11). **No live count was
found: no stored run is predicted to move.** The check can still see one: the control (CL8) runs the shim with no P.

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | `chain_logs --chains 40` | no REFUSED; 40 sections; **in chains 39-40's sections** no WIDE, REFUSED or OWNED BY line; with those two sections cut, byte-identical to row931/chain-logs-931.out |
| CL2 | chain 39 | **13 attributed, 0 UNCITED, 0 ABSENT**; per stage 2 · 3 · 4 · 4, the logs exactly as tabulated (BLIND) |
| CL3 | chain 40 | **13, 0, 0**; per stage 3 · 2 · 4 · 2 · 2, the logs exactly as tabulated (BLIND) |
| CL4 | selftests | chain_logs `SELFTEST PASS: 5 of 5 arms` with 40 chains; census_928 2 of 2 |
| CL5 | coverage (`uncovered_924 --chains 40`) | in a declared span **1006**; in none **56**: 1..50, 86, 304, 1063..1066 |
| CL6 | headlines (`headline_rows --chains 40`) | byte-identical to row931/headline-rows.out (no headline theorem's adding row is 860 or 862: row931's output names neither) |
| CL7 | census (`census_928 --chains 40`) | first line `40 chains, 354 chain files` … `13 in no span`; population 9 (5, 7, 26, 86, 304, 1063..1066); chains 39 and 40 read `0` in no span; `cited by two or more chains: 0`; CONTROLS yes, rc 0. Their in-another-span counts are NOT predicted (that is a citation census) |
| CL8 | CONTROL: `shim_929.py` with NO P, 40 chains declared | rc 0, `6 of 6 hold`; byte-identical to `shim_929.py 40`; each differs from row931/shim-931.out in exactly 4 lines (E1, E2 `K=38 … --chains 38` → 40; R1 `1..38` → `1..40`; R2 `K=39` → `K=41`, `1..38` → `1..40`): an unpinned count moves, and the comparison sees it |
| CL9 | run_931 as stored, 40 chains declared | rc 0; 10 of 10 files byte-identical to row931's (no red: nothing in it reads a live count) |
| CL10 | the stored runs (regen_932: regen_931's thirteen, then run_931) | the thirteen lines equal regen-931.out's (only row927's help.out and refusals.out differ, by the same diff), run_931 `same=10`, `regen_932: rc 0` |
| CL11 | mutants | no stored mutant output (rows 916, 918, 920, 924, 927, 928) moves: the new chain files reach no older mutant's red set |
| CL12 | late (`chain_logs_at.py 40 --late --chains 40`) | the LATE block equals row931/late-38.out's (chains 39-40 cite no number past their ends in no span, and none before their starts in no span) |
| CL13 | the shim at 40 | `shim_929.py 40`: 6 of 6; E1-E2 K=40 IDENTICAL; R2 K=41 REFUSED `1..40` |

CL5's figures: 980 + 26 in a span; 82 − 26 in none. CL7's 354: 344 distinct chain files at 38 chains + 10 new (none is in a
declared chain, by import).

## What would show this page wrong
- **The likeliest falsifier, named from the history:** 9d413703's addenda naming a P5d log. In RESULTS-MUSL-ITEM5-P5B or
  -P5C, bf-1017 or 1018 moves into chain 40's stage 2 or 3 (the mirror case, rows 922 and 924: an earlier stage file citing
  the later log). In PRICE-MUSL-ITEM5 it moves nothing (chain 40's logs are another span for chain 39) but adds an
  in-another-span citation, which CL7 does not predict.
- A page citing the next step's logs ahead (a `**Next:**` naming them): the probe page naming bf-997..999, H3 naming
  P5a's, P5a naming bf-1011. In chain 39 the move is earlier by a stage; across the chains it moves nothing.
- A REFUSED span end: RESULTS-TRIPLEH-PROBE not citing bf-995 (its commit names it; the page is not read), H3 not citing
  bf-1007, P5a not citing bf-1008, P5e not citing bf-1020.
- A number in no span (CL7, CL12): PRICE-MUSL-ITEM5 citing an early probe log in 1..50, or a page citing the v1.1.2 header
  fix's bf-1063..1066 (row 879, after these rows: only by a later edit).
- A WIDE line (a quoted census population such as `bf-941..1020`); then row924's M2 mutant reds more arms (CL11).

## LIMITS
The rows state their logs; the headers name a module; this page reads neither file's citations. All three are labels, not
provenance records. bf-1..50, 86 (LATE), 304 (LATE) and 1063..1066 (LATE) stay in no span. Two chains, not one, is a choice
(declared above): read as one campaign, rows 859-862 would be one chain of 26 in 9 stages with the same logs.
