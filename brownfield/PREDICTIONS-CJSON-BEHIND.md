# PREDICTIONS-CJSON-BEHIND: which load it is that faults (row 1057)

Written 2026-12-21 by the 318th vir head, on local branch `brownfield-cjson`, before any build of the changes below. `cj_faults` (row 1052) says that the run reaches "a state that faults". RESULTS-CJSON-DOMAIN says more, that this state is a load of the
first cell behind the buffer, and the read of that row (row 1055) found that only the proofs say so. This row makes it a theorem. The source's term only. The row stops at 5 builds.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

## The claim
`cj_reads_behind`: for every text s with `minify s = none`, from the buffer of |s| + 1 cells that holds s and its NUL, the run of T's hardened term reaches a load at index |s| + 1 of that buffer, which still has |s| + 1 cells there.

## How
`TripleF P e Q` has carried a Q that says nothing, so that its rules have the types of the rules of `Triple`. Now Q speaks of the fault: "from every store of P the run of e reaches a load that the store refuses, and Q holds of the pair (capability,
index) of that load and of the part of the store that is not the frame". Every rule hands Q on as it is, so the 18 rules that are made by rename keep their texts, and so does the command `faultise`. What changes by hand: the definition, one line of the
backward rule, the rule about the load, the three uses of the doors, the four ends, and the last theorem. Both files stay generated.

## Predictions
| id | prediction |
|---|---|
| BH1 | TripleF.lean and FaultOf.lean are green at the first build that has the new definition; of the eight rules by hand, six keep their proofs to the letter, and the 18 by rename keep statement and proof. |
| BH2 | `faultise` takes the same 20 lemmas, and FaultOf.lean is not touched. |
| BH3 | The statements of `cj_faults`, `cj_safe_iff`, `cj_returns_iff` and `cj_faults_D1` do not change by a letter. |
| BH4 | GreenCjF.lean with `cj_reads_behind` is green within 3 builds; the printed names on propext, Classical.choice and Quot.sound at most. |
| BH5 (it can fail) | A red file, each with one error: the same theorem at index \|s\|, the NUL's own cell; the same at a closed text, `/*/`; and the outer door at an index two behind the buffer. |

## What would show it wrong
An open text whose run stops at another load than the first behind the buffer. RESULTS-CJSON-DIFF has the native reads at one past the end, 3,189, and at two past, 251, an open comment; for those T's probe comes one step before the read.

*attempts/GreenCjFRed.lean (bf-1391) was written against the doors as they were; its KD2 speaks of any Q and is not built again. The new red file takes its place.*

## Addendum 1 (after bf-1396, which is green at its first build; before the red file is built)
`attempts/GreenCjFRed2.lean`, bf-1397: `saltbuild EXIT=1` with exactly 3 errors. BK1 (index |s|), line 13, a type mismatch. BK2 (`/*/`), line 18, "`decide` proved that the proposition … is false". BK3 (two behind), line 22, `omega` cannot prove it.

*Scored the same day in RESULTS-CJSON-DOMAIN.md, rows 1057 and 1058: BH1 to BH7 HOLD.*

## Addendum 2 (row 1058, the non-author read, before the two changes below are built)
The read takes two findings into the files. (1) `LoadOut` did not say that the part of the store Q speaks of is disjoint from the frame; now it does. (2) `cj_faults` and `cj_reads_behind` each give a state, and no theorem said that it is one state:
`cj_fault_is_behind` says that EVERY state of the run that faults is that load.

| id | prediction |
|---|---|
| BH6 | Green at the first build. Of TripleF.lean's 27 theorems two change (`loadOut_faults`, `load_outF`), in their proofs only; of GreenCjF.lean's, `cj_reads_behind`, in its proof only; no statement that was there changes. |
| BH7 (it can fail) | A red, attempts/GreenCjFRed3.lean, one error: BK4, the new theorem at index \|s\| + 2, line 14, a type mismatch. That is where the C reads after an open comment. |

