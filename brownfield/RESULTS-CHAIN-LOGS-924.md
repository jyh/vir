# RESULTS-CHAIN-LOGS-924 — STATUS-vir row 924: chain_logs over the 19 plain theorems row 923 left UNMEASURED
Pinned at f8e8c1d9 (PREDICTIONS-CHAIN-LOGS-924); Add. 1 (the refusal and its remedy) pinned at cf653280, before the rule
changed. No Lean. tools/chain_logs.py declares chains 24-26 as data and changes two rules (below); outputs and scripts in
object-NEXT887/row924/ (run_924.sh regenerates every figure below; score_924.py; plants_924.py; row924_mutants.py;
uncovered_924.py).

**7 of 10 scored HOLD, 3 FALSE (CS1, CS3, CS4), and CS8 HOLDS by the stored runs' own diff -r: 8 of 11.** score_924.py exits 0
iff the run reproduces the RECORDED verdicts. RECORDED's CS1-CS6 were read from the runs before the scorer existed; CS7, CS9 and
CS10 were written as the pin's HOLDS before the scorer's first run, which reproduced them. plants_924: 11 of 11 plants move
exactly their named predictions. All three chains' TOTALS hold; chains 24 and 25 split differently by stage.

## Two defects in the tool, each found by this row and each red backwards
- **Logs under 100 read ABSENT.** logs/ stores bf-001..bf-099 zero-padded; the tool opened `bf-%d.log`. Found before the pin
  (from the directory's names) and pinned as CS2. Fixed by one path function `bf-%03d.log` (the same name for every n >= 100,
  so no stored run moves). Selftest L3 widened: every `bf-N.log` in logs/ reads present. Mutant M1 (the old name) reds L3 only
  and reads chain 24 as 0 attributed, 0 UNCITED, 35 ABSENT, the reading the unchanged rule gave at cf653280.
- **A wide range refused the run.** RESULTS-CARES-VERSIONS-X86.md:19 quotes the stage census's population ("population
  bf-196..bf-456: 261 logs"), which the rule read as a range wider than 60 and refused (rc 5). NOT found before the pin: CS1
  FALSE. Remedy pinned in Add. 1, then written: a wide range is read as its two ends and printed as one `WIDE` line in its
  chain's section. Selftest L2 gains the fixture. Mutant M2 (the refusal restored) reds L2 only and REFUSES `--chains 26`.
- Both widened arms keep the printed `SELFTEST PASS: 5 of 5 arms` line that five stored runs hold.

## The chains as measured (`--chains 26`, their sections)
**Chain 24** `the probes through the proved compiler (rows 517-527)`: span bf-051..085 (35 numbers), **34 attributed, 1
UNCITED, 0 ABSENT**. Stage A **4** (51..52, 56, 58) · stage B 3 (53, 55, 61) · land **5** (57, 59..60, 63..64) · the
target-side price 0 · u32_add concrete **14** (62, 65..77) · autoImplicit off **0** · land concrete 3 (78..80) · ilen survey 0 ·
land 1 && 1 2 (81..82) · land every a b 3 (83..85). UNCITED: bf-054 (Brownfield.TLLiftPhi), as predicted.
**Chain 25** `sudo p1 through the B chain (row 705)`: span bf-400..411 (12), **12 attributed, 0 UNCITED, 0 ABSENT**. 0a 1 (400)
· 0b **5** (401..405) · 1 **0** · 2 **1** (406) · 3 1 (407) · 4 **4** (408..411) · item 5 at x86 **0**.
**Chain 26** `c-ares item 5 at x86 (row 722)`: span bf-412..456 (45), **45 attributed, 0 UNCITED, 0 ABSENT**, each of the 26
stages exactly as pinned; one WIDE line (bf-196..456 in RESULTS-CARES-VERSIONS-X86.md).

## Where the stages moved: two shapes the earliest-stage rule reads as ownership
1. **An addendum on an earlier stage citing the later log that found its defect.** RESULTS-TYPED-PROBE:74/76/82 (Add. 2, the
   auto-bound correction) cites bf-056 and bf-058 (land's runs), so stage A takes them. RESULTS-LAND:67-70 (the F1 addendum)
   cites the bf-060 audit and AUTOIMPLICIT's bf-063/064, so land takes them and autoImplicit off reads 0. The page named the
   first; it predicted bf-060 at S6 and 063/064 at S5 (TARGET-B2:51 and B4:36 do cite `bf-062 to …`, but land is earlier).
2. **A `**Next:**` line naming the next stage's logs before they ran.** RESULTS-SUDO-P1-CV:39 names bf-404 and bf-405
   (stages 1 and 2); RESULTS-SUDO-P1-X86:40 names bf-410 and bf-411 (item 5). So two stages whose own greens these are read 0.
   The page named the shared commit d36ff6bd as the risk; the shape is a forward pointer, and SUDO-P1-X86 is not in that
   commit.

## Scores
| id | prediction | measured | verdict |
|---|---|---|---|
| CS1 | the run (the rule at the pin): no REFUSED; 26 sections | REFUSED on bf-196..456 (M2 reproduces it) | **FALSE** |
| CS1' | (Add. 1) no REFUSED; 26 sections; exactly one WIDE line, chain 26's | as predicted | HOLDS |
| CS2 | the unpadded name: chain 24 0 attributed, 0 UNCITED, 35 ABSENT | as predicted (M1 reproduces it); its second clause unreadable (REFUSED), Add. 1 | HOLDS |
| CS3 | chain 24: 34 / 1 (bf-054) / 0; stages 2·3·4·0·16·1·3·0·2·3 | totals as predicted; stages 4·3·5·0·14·0·3·0·2·3 | **FALSE** |
| CS4 | chain 25: 12 / 0 / 0; stages 1·3·1·2·1·2·2 | total as predicted; stages 1·5·0·1·1·4·0 | **FALSE** |
| CS5 | chain 26: 45 / 0 / 0; 26 stages as tabulated | as predicted | HOLDS |
| CS6 | row 705's 12 logs, row 722's 45 | 12, 45 | HOLDS |
| CS7 | the first 23 sections and LIMITS byte-identical to row 923's | identical | HOLDS |
| CS8 | six stored runs regenerate as at the pin's control | each `diff -r` shape equal to the control's | HOLDS |
| CS9 | `--chains 26`: MEASURED 74, UNMEASURED 0; the 19 one label each; 55 lines unchanged | as predicted (21 lines move: 19 labels, POPULATION, by-row) | HOLDS |
| CS10 | selftests 5/5, 3/3, row920 1/1; (Add. 1) M1 reds L3 only, M2 L2 only | as predicted; row924_mutants 2 of 2 | HOLDS |

## The population and what stays in no chain
`headline_rows --chains 26`: POPULATION 74, **MEASURED 74, UNMEASURED 0**. Every headline theorem's adding row now lies in a
declared chain's title rows (a label, not a provenance record). uncovered_924: of 1,062 logs, 791 lie in a declared span and
**271 in none**: 1..50, 86..197, 304, 346..399, 457..472, 652..659, 995..1020, 1063..1066. Row 924's L1/L2 stages are
bf-086..197 of these (112), not bf-092..197 as the row wrote; they go to a new row.

## LIMITS
A citation is not a provenance record, and the earliest-stage rule reads a correction's addendum and a forward pointer as
ownership (the two shapes above); the stage figures are the rule's, the totals are the spans'. The title rows are labels. A
WIDE line names a range the rule did not read as a run; its interior is cited by nothing through it.
