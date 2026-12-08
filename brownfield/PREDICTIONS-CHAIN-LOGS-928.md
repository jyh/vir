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
