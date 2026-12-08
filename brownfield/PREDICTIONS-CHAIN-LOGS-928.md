# PREDICTIONS-CHAIN-LOGS-928 — STATUS-vir row 928: a chain's own log past its declared span
Pinned BEFORE the census runs over the declared chains and before tools/chain_logs.py is edited. No Lean. RESULTS-CHAIN-LOGS-926
("Not measured here") named two such logs by hand: bf-086 (row 527's TARGET-LANDALL Addendum 1, past chain 24's bf-085) and
bf-304 (adler plain S2B's, past chain 20's bf-298). This row derives the population instead of typing it, then decides each
member by a rule fixed here.

## The census, declared at the pin
object-NEXT887/row928/census_928.py (committed with this file; only its `--selftest` has run, 2 of 2 arms, and it reads no
declared chain): for each of the 31 declared chains, every number its own stage files cite (chain_logs's `cites`, read line by
line so each hit names file:line) that lies outside its span, classed IN ANOTHER SPAN (some other declared chain's span holds
it) or NO SPAN. Each NO-SPAN hit prints its chain, stage, file:line, the `pieces` kind of the citing text (body, next-*,
add-*), whether logs/ holds it, and its header module. Controls, printed, exit 1 on failure: the line-by-line reading equals the
whole-file reading on every chain file; every NO-SPAN log is in the population of logs in no span (uncovered_924's reading).

## Predictions about the census (scored at RESULTS-CHAIN-LOGS-928)
| id | prediction |
|---|---|
| CS1 | bf-086 is in the NO-SPAN population, cited by chain 24 (the probes) at its last stage, `land every a b (row 527)`, in RESULTS-TARGET-LANDALL.md, by an add-* piece; logs/ holds it |
| CS2 | bf-304 is in the population, cited by chain 20 (adler plain S2B) at stage `4` (RESULTS-ADLER-X86.md) by a body piece; logs/ holds it |
| CS3 | the population holds MORE than those two distinct numbers |
| CS4 | at least one population number is cited ONLY by next-* pieces (a forward pointer, not the chain's work) |
| CS5 | no population number is cited by two or more chains |
| CS6 | at least 16 of the 31 chains cite some number in ANOTHER chain's span (a cross-reference) |
| CS7 | both controls read yes, and the census exits 0 |

CS3-CS6 are guesses made without reading the stage files for these numbers; CS1-CS2 are read from RESULTS-926 and the CHAINS
comment, not from the census.

## The decision, fixed here before the census
- **D1 (which members are taken):** a NO-SPAN number n of chain c is TAKEN iff logs/ holds it and some piece of c's own files
  citing it is not next-* (a `Next` label or section points forward; an addendum or a body line records the chain's work).
  Every other member is a printed LIMIT, by number.
- **D2 (how; a third arm beside the row's two, declared):** the row offers "widen each span (its stored run re-pinned)" or "a
  printed LIMIT". Both move the DEFAULT output, which ten stored runs (price916/917, rows 918-927) read and their scores read
  by text; rows 924-927 each kept "every stored run regenerates". So a taken member enters as an OPT-IN reading,
  `--late`, in the form row 927's `--tiers` took: under it each chain's taken members are added to that chain as single
  members past its span (the logs between are not added: they stay whichever chain reads them now), attributed by the ONE
  existing rule (the earliest stage citing it), and a LATE block prints each taken member and each LIMIT member. The default
  output is unchanged to the byte. The taken list is DATA in the tool (`LATE`, chain title → numbers), checked at every
  `--late` run: each listed number must be outside its chain's span, in no declared span, and cited by the chain's files, or
  the run is refused.
- **D3:** the predictions for `--late` (each taken member's stage, every moved line, the stored runs) are pinned as Addendum 1
  of this file, after the census and BEFORE the tool is edited.

## Addendum 1 — after the census (object-NEXT887/row928/census-928.out, rc 0), BEFORE chain_logs is edited
**The census, as read (scored at RESULTS):** 16 numbers in no span, cited by 8 chains' own files, every one with a log; no
citation is a next-* piece; bf-356 is cited by chains 1 and 2. bf-304 is cited at stage `3` (RESULTS-ADLER-SRC.md:49, an
add-section), not stage 4.

**D1 is a rule defect, and D1' replaces it (INFORMED by the census, declared).** D1 as pinned takes all 16. Every citing line
was read by hand: 10 numbers are EARLIER logs a stage refers to, not its work — bf-356/357 (chains 1 and 2: a home-path note's
control), bf-350 · bf-385 · bf-389 (chains 25, 26: the source build time a CV port is compared against), bf-383..385 and
bf-389 (chain 26's versions: "are not row 722's"), bf-005 · bf-007 · bf-026 (chain 27: Green.lean's earlier build times).
The other 6 are the chain's own later work: bf-086 (row 527's Add. 1 score), bf-304 (adler's stage-3 audit), bf-1063..1066
(row 879's header fix, the v1.1.2 witness rebuilt). Every one of the 10 lies BEFORE its chain's span start; every one of the
6 lies PAST its span end. A declared span starts at the chain's first log (the SPAN CHECK reads it at the first stage), so a
number before it predates the chain. **D1': a NO-SPAN number is TAKEN iff it lies past its chain's span end and logs/ holds
it; one before the span start is a LIMIT.** D2 and D3 stand. "In no declared span" reads EVERY declared chain's span,
whatever `--chains K` shows.

**The change, declared:** `LATE` (data, chain title → numbers): musl v1.1.2 → 1063..1066; adler plain S2B → 304; the probes →
86. `attribute(…, late=())` walks the span, then the late numbers, through its ONE existing loop. `--late` (no value, once;
combines with `--chains` and `--tiers`) passes each chain's LATE numbers, refuses (rc 5) a LATE number that is not past its
chain's end, lies in a declared span, has no log or is cited by no file of its chain, and appends a LATE block (after LIMITS,
and after TIERS when both): the rule, one `TAKEN` line per chain (its runs and the stage(s) owning them), one `LIMIT` line per
chain citing a no-span number before its start, an `UNDECLARED` line (past an end, cited, in no span, not in LATE), a total.
Without `--late` the report is unchanged to the byte.

| id | prediction |
|---|---|
| LT1 | `--late --chains 31` differs from row927/default-31.out in EXACTLY 6 lines, then the appended block: chain 1's header `54 attributed` → `58`, its `M C B R G` line `13  979..991` → `17  979..991, 1063..1066`; chain 20's header `17` → `18`, its stage `3` line `4  293..296` → `5  293..296, 304`; chain 24's header `34` → `35`, its `land every a b (row 527)` line `3  83..85` → `4  83..86`. No UNCITED, ABSENT, OWNED BY or WIDE line moves |
| LT2 | its LATE block: TAKEN musl v1.1.2 1063..1066 (M C B R G), adler plain S2B 304 (3), the probes 86 (land every a b (row 527)); LIMIT musl v1.1.2 356..357, musl M2 356, sudo p1 350, c-ares item 5 at x86 383..385, 389, the block stepper 5, 7, 26; UNDECLARED none; 6 logs taken in 3 chains, 11 numbers a LIMIT in 5 chains |
| LT3 | `--late --chains 26`: the same 6 lines against row927/default-26.out; the block the same less the block stepper's LIMIT (8 numbers in 4 chains) |
| LT4 | `--late --tiers next,add --chains 31` against row927/tiers-next,add-31.out: the same 6 lines; the TIERS block gains `TIER-2 ONLY musl v1.1.2: 1063..1066` and `… adler plain S2B: 304`, the probes' line reads `61, 86`, and its total `36 logs in 5 chains` → `42 logs in 7 chains` (each taken member is cited by add-section pieces only) |
| LT5 | refusals, each rc 5 with a REFUSED line: `--late --late`; `--late 26`; LATE planted with bf-299 for adler (inside X86Gen's span) |
| LT6 | `--selftest` stays `5 of 5 arms`: the late plant (span 941..942; a cites 941 942, b 942 944; late 944) reads 2·1, and 2·0 without late, inside L4; LATE equals the past-end population of the declared chains, inside L5 |
| LT7 | mutants: N1 the loop drops the late numbers → reds L4 only; N2 the population takes every NO-SPAN number (D1 as pinned) → reds L5 only; every older anchor (row916 M4-M6, row918 M11, row924 M1-M2, row927 T1-T3) occurs exactly once |
| LT8 | every stored run regenerates (regen_928.sh, regen_927's loop plus run_927, run_916 read against price917): every file SAME and rc 0, except row927/help.out (the new usage lines) and row927/refusals.out (the `--tier next` refusal's usage gains `[--late]`), which differ in exactly those lines; score-927.out stays SAME (its TL8 reads help.out against the live docstring) |
| LT9 | census_928 reruns byte-identical after the edit (it reads `cites`, `pieces` and the spans, none of which moves) |

## Addendum 2 — the first build's miss, and its remedy, pinned BEFORE the remedy is written
The tool as first built (LT6's L5 clause read the DECLARED chains: LATE = their past-end population, and `late_check` passes)
was regenerated by regen_928.sh: **run_924 did not regenerate** (object-NEXT887/row928/red/regen-928-first.out). row924's M1
(unpadded log names) now reds L3 AND L5 (bf-86's log reads absent, so `late_check` refuses), and M2 (a wide range refuses)
crashes the selftest (EXC: `late_population` reads CENSUS-S2B's bf-196..456 outside any `outcome`). So score-924 and
plants-924 moved too; every other run, run_916 against price917 included, regenerated except row927's predicted two. The pin
missed that two older mutants read the selftest's arm set on DECLARED-chain inputs. LT8 is scored FALSE at that run.
**The remedy:** the L5 clause reads a FIXTURE: chain P (span 941..942; files cite 941, 942, 944 and 930, and 950 in Q's span),
chain Q (950..951). `late_population` must read P as past [944], before [930], Q as nothing; `late_check` must pass {P: [944]}
and refuse {P: [950]} (inside Q's span). Every fixture number is ≥ 100 with a log (M1 cannot touch it) and no range is wide
(M2 cannot). The declared-chain check stays where it binds: every `--late` run (`late_check` refuses, `UNDECLARED` prints).
| id | prediction |
|---|---|
| LT6' | `--selftest` stays `5 of 5 arms` with the fixture clause; LT6's "on the declared chains" is scored FALSE as written (the clause it named moved) |
| LT7' | N1 still reds L4 only and N2 L5 only (N2 makes the fixture's 930 past); every anchor still occurs once |
| LT8' | regen_928.sh: every stored run rc 0 and every file SAME, except row927's help.out and refusals.out as LT8 says |
| LT1-LT5, LT9 | unchanged by the remedy (the report path is not touched) |
