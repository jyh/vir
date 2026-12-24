# PREDICTIONS-CJSON-S4: the claim of cJSON_Minify v1.7.10, and that the term returns (row 1049, L2 S4)

Written 2026-12-21 by the 316th vir head, on local branch `brownfield-cjson`, before any build of the object, which is committed with this page. The row is bounded: S3 and S4 in 8 builds at most, then a stop before x86.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

## The object
`Brownfield/GreenCjJ4.lean`, by hand.
- **`all`:** the four headers' statements (`At` at 3 top, 15 line, 23 block, 32 str) at every text, by one induction on the length. Each way a text can begin goes to one lemma of S2 or S3; where `mini` is `none` there is nothing to show.
- **`cj_claim : CjClaim`,** the statement of S1 as it stands, by `claim_of_top`.
- **`cj_total`:** the same with `TripleH`, the triple that also says that every run from the precondition reaches a `ret`. The non-author read (row 1047) found that S1's pages said "returns" where the claim, a partial triple, does not. It is made by
  `totalise` (row 991) from the proof term of `cj_claim`, and checked by the kernel.
- **`cj_runs`:** a sentence with no triple in it. From a store that is the buffer and nothing else no reachable state faults, and one of them is a return of 0 with the SPEC's buffer. **`cj_D3`:** at `{"a" : 1}`, no premise left.

## Predictions
| id | prediction |
|---|---|
| CF1 | `Brownfield.GreenCjJ4` builds, `saltbuild EXIT=0`, within 3 builds; the six printed names rest on propext, Classical.choice and Quot.sound at most. |
| CF2 | `CjClaim` is proved as S1 states it: no premise is added, no statement of S1, S2 or S3 is changed for it. |
| CF3 | `totalise cj_claim` is accepted without a new rule. `st1`, which S1 had to add, is made of `stR` and `pre_conseq`, and both have a total twin. |
| CF4 | The induction needs no fact about the buffer: `at_top`, `at_line`, `at_block`, `at_str` and `all` do not name `bufAt`, `cur` or `RegionAt`. |
| CF5 (it can fail) | A red file, written when this one is green: the claim without `Text s`; the claim with the cells behind the NUL cleared; the claim for an open string; and the total form at the buffer of `"\`. |

## What would show it wrong
`totalise` refused: then some rule under the claim uses that the triple is partial, and the page says which. A premise that has to be added to `CjClaim`: then S1's statement was wrong, and it is written down as that.

## Addendum 1 (after S3 is green, bf-1383; before any build of this page's object or of its reds)
`attempts/GreenCjJ4Red.lean`, bf-1386, if bf-1384 is green: `saltbuild EXIT=1` with exactly 5 errors. KF1 (a NUL inside the text), line 13, and KF3 (an open string), line 21, and KF4 (the total form at the string of CVE-2019-11834), line 25: "`decide`
proved that the proposition … is false". KF2 (the cells behind the NUL cleared), line 17, and KF5 (the total form from `cj_claim` alone; added to the four above), line 29: a type mismatch.

## Addendum 2 (2026-12-21, row 1050, the 317th vir head; before bf-1387)
The non-author read found that `cj_runs` asked for one thing that the page's sentence does not name: that the store is well formed (`Store.WF σ`). It follows from the premise beside it, since a store that is one region of at
least one cell is well formed (`STU.wf_region`, StoreUnion.lean, row 807). The premise is taken out; no other statement of the file is touched.
| id | prediction |
|---|---|
| CF6 | bf-1387, `Brownfield.GreenCjJ4`: `saltbuild EXIT=0` at the first build; the six printed names on the same three axioms; `totalise` rewrites 84 declarations, as before. |
