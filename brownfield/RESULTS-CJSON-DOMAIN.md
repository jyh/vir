# RESULTS-CJSON-DOMAIN: cJSON_Minify v1.7.10 is safe exactly on the closed texts (row 1052)

Scored 2026-12-21 by the 317th vir head, on local branch `brownfield-cjson`, against PREDICTIONS-CJSON-DOMAIN (fd23db2f; Addendum 1 at 70b5b81d). Four builds: bf-1388 and bf-1389 red, each at one line of one lemma, bf-1390 green (the file in 10 s),
bf-1391 the reds.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**In one sentence** (`cj_safe_iff`): from a buffer of |s| + 1 cells that holds a text s and its NUL, the run of T's hardened term never faults if and only if every string and every block comment of s is closed.

## The theorems (`Brownfield/GreenCjF.lean`)
| name | what it says |
|---|---|
| `cj_faults` | for every text s with `minify s = none`, at every address, the run reaches a state that faults |
| `cj_safe_iff` | no state of the run faults if and only if `minify s` is not `none` |
| `cj_returns_iff` | the run returns if and only if `minify s` is not `none` |
| `cj_faults_D1` | the string of CVE-2019-11834, from a store that L2's own operations build: no premise is left |

`cj_runs` (RESULTS-CJSON-S4) says what the buffer holds when it returns. The class is that of the two CVEs as RESULTS-CJSON-DIFF.md draws them: a
string that is not closed, or that ends in a backslash (CVE-2019-11834), and a block comment that is not closed (CVE-2019-11835). Row 919 had refuted one text of each.

**Where it reads behind the buffer.** In an open comment the search stops at the NUL, and the step over the comment's end goes on all the same. In an open string the NUL is copied as the closing quote would be, and the outer loop goes
on behind it. Behind a last backslash the NUL is copied as the escaped byte, and the string goes on.

## Scores
| id | verdict | measured |
|---|---|---|
| CD1 | **HOLDS** | TripleF.lean and FaultOf.lean at bf-1388, their first build; GreenCjF.lean at bf-1390, its third; the six names on propext, Classical.choice, Quot.sound |
| CD2 | **HOLDS** | 20 lemmas of 20, no rule added |
| CD3 | **HOLDS** | no file that was there before the pin is changed between it and bf-1391 (`git diff --diff-filter=MDR`) |
| CD4 | **HOLDS** | `faultise c48` is refused by the kernel, at `conseq`, the rule about the post that the `ret` rule is made of |
| CD5 | **HOLDS** | bf-1391 `saltbuild EXIT=1`, 4 errors, at 12, 16, 19 and 24, of the kinds pinned |

**No block was run again.** The block lemmas of S1 to S3 say: if the triple holds from the next block, it holds from this one. Their proofs are made of rules that go one step forward, so the same proofs, with each rule read as its twin,
say: if the run from the next block reaches a fault, so does the run from this one. `faultise` rewrites the proof terms and the kernel checks them. New by hand: five short block proofs, one rule (a load outside of its region is a
fault), and the four ends of an open text. `FaultOf.lean` names no program, so it can be used for any other of the layer.

## What it is not
- T's term, not the C: no theorem covers T. In the C the same reads are undefined behaviour; what a compiled program does there is not said.
- The buffer is exactly |s| + 1 cells. In a longer one the first read behind the text is in the buffer, and nothing is said.
- "Closed" is the SPEC's word: `/*/` is a closed comment for this function.
- v1.7.10 only.
- The source's term, not the machine's.
- No non-author has read this page or the three files.
