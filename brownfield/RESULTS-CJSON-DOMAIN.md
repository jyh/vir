# RESULTS-CJSON-DOMAIN: cJSON_Minify v1.7.10 is safe exactly on the closed texts (row 1052)

Scored 2026-12-21 by the 317th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-DOMAIN (fd23db2f; Addendum 1 at 70b5b81d). Four builds: bf-1388 and bf-1389 red, each at one line of one lemma, bf-1390 green (the file in 10 s),
bf-1391 the reds. bf-1395 is green again after the non-author read (row 1055), which changed a comment and what one command prints.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**In one sentence** (`cj_safe_iff`): from a buffer of |s| + 1 cells that holds a text s and its NUL, the run of T's hardened term never faults if and only if every string and every block comment of s is closed.

## The theorems (`Brownfield/GreenCjF.lean`)
| name | what it says |
|---|---|
| `cj_faults` | for every text s with `minify s = none`, at every address, the run reaches a state that faults |
| `cj_reads_behind` (row 1057) | and the run reaches a load of the first cell behind the buffer: index \|s\| + 1 of the region at p, which has \|s\| + 1 cells there |
| `cj_fault_is_behind` (row 1058) | and it is one state: whatever state of that run faults, it is that load |
| `cj_safe_iff` | no state of the run faults if and only if `minify s` is not `none` |
| `cj_returns_iff` | the run returns if and only if `minify s` is not `none` |
| `cj_faults_D1` | the string of CVE-2019-11834, from a store that L2's own operations build: no premise is left |

`cj_runs` (RESULTS-CJSON-S4) says what the buffer holds when it returns. The class is that of the two CVEs as RESULTS-CJSON-DIFF.md draws them: a
string that is not closed, or that ends in a backslash (CVE-2019-11834), and a block comment that is not closed (CVE-2019-11835). Row 919 had refuted one text of each.

**Where it reads behind the buffer.** In an open comment the search stops at the NUL, and the step over the comment's end goes on all the same. In an open string the NUL is copied as the closing quote would be, and the outer loop goes
on behind it. Behind a last backslash the NUL is copied as the escaped byte, and the string goes on.
At each of the four ends the term stops at a load of the first cell behind the buffer. In the comment that load is T's probe for `json += 2`: the C has no read there; it makes a pointer behind the buffer's end, and reads one cell further
on (RESULTS-CJSON-DIFF: 251 reads at two past). That is `cj_reads_behind`; until row 1057 only the proofs said so.

## Scores
| id | verdict | measured |
|---|---|---|
| CD1 | **HOLDS** | TripleF.lean and FaultOf.lean at bf-1388, their first build; GreenCjF.lean at bf-1390, its third; the six names on propext, Classical.choice, Quot.sound |
| CD2 | **HOLDS** | 20 lemmas of 20, no rule added |
| CD3 | **HOLDS** | no file that was there before the pin is changed between it and bf-1391 (`git diff --diff-filter=MDR`) |
| CD4 | **HOLDS** | `faultise c48` is refused by the kernel, at `conseq`, the rule about the post that the `ret` rule is made of |
| CD5 | **HOLDS** | bf-1391 `saltbuild EXIT=1`, 4 errors, at 12, 16, 19 and 24, of the kinds pinned |

**No block was run again.** The block lemmas of S1 to S3 say: if the triple holds from the next block, it holds from this one. Their proofs are made of rules that go one step forward, so the same proofs, with each rule read as its twin,
say: if the run from the next block reaches a fault, so does the run from this one. `faultise` rewrites the proof terms and the kernel checks them. New by hand: five short block proofs, seven twins of rules, one new rule (a load
outside of its region is a fault), and the four ends of an open text. `FaultOf.lean` names no program. It takes a proof whose rules all have a twin: six of the 30 that `totalise` knows have none (`#faultise_rules` prints them), and the
proofs of the c-ares whole use three of those.

## Row 1057: which load it is (PREDICTIONS-CJSON-BEHIND, pinned at 863e4a4d; two builds, bf-1396 and bf-1397)
The predicate that the twins speak of has a postcondition Q, as `Triple` has. Until now it said nothing; now it speaks of the load that the store refuses, of its capability and index and of the store there. Every rule hands Q on, so nothing
else had to change.

| id | verdict | measured |
|---|---|---|
| BH1 | **HOLDS** | bf-1396, the first build; of 26 rules, two changed (`step_backF`, `load_outF`), and one is new (`loadOut_faults`: such a load is a fault) |
| BH2 | **HOLDS** | the same two `faultise` lines, 20 lemmas; FaultOf.lean not touched |
| BH3 | **HOLDS** | the four statements compared as text with a30bf81a's: the same |
| BH4 | **HOLDS** | one build; the seven printed names on propext, Classical.choice, Quot.sound |
| BH5 | **HOLDS** | bf-1397 `saltbuild EXIT=1`, 3 errors, at 13, 18 and 22, of the kinds pinned |

Read by a non-author the same day (row 1058): the theorem, its counts and its scores hold. Two things were added, in two builds (bf-1400 green, bf-1401 the red):
- Two theorems each gave a state, and this page called it one. `cj_fault_is_behind` says so now: the run is deterministic, and a state that faults has no step.
- `LoadOut` says that the part of the store that Q speaks of is disjoint from the frame. For cJSON the frame is empty and nothing changes; it matters only to a use under a frame, and there is none yet.

| id | verdict | measured |
|---|---|---|
| BH6 | **HOLDS** | bf-1400, the first build; two proofs changed in TripleF.lean and one in GreenCjF.lean, one theorem new, no statement changed |
| BH7 | **HOLDS** | bf-1401 `saltbuild EXIT=1`, 1 error, at 14, a type mismatch |

**A shorter sentence that is false:** "on an open text cJSON_Minify reads the first cell behind its buffer". T's term does. The C does for an open string; for an open comment it reads the second (251 of the 3,440 native reads), and the first is T's probe.

## What it is not
- T's term, not the C: no theorem covers T. In the C the same step is undefined behaviour, a read behind the buffer or, in the comment, a pointer behind its end; what a compiled program does there is not said.
- The buffer is exactly |s| + 1 cells. In a longer one the first read behind the text is in the buffer, and nothing is said.
- "Closed" is the SPEC's word: `/*/` is a closed comment for this function.
- v1.7.10 only.
- The source's term, not the machine's.
- Read by a non-author the same day (row 1055): the theorems, the counts and the scores hold; three sentences of this page were corrected.
