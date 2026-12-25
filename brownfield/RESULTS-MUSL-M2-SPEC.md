# RESULTS-MUSL-M2-SPEC — M2's spec and `walkM2_ends` (STATUS-vir row 864), scored against PREDICTIONS-MUSL-M2-SPEC (5b352107)

**1 of 4 HOLD, 1 PART FALSE, 2 FALSE. The object is green:** `Brownfield.DNS.walkM2_ends` is proved (bf-1022, `saltbuild
EXIT=0`, 0 errors). Under B1's `0 ≤ src` alone, M2's spec returns at the fuel `dnBoundM2` = src + 2·max(cap, 0) + 1. Its
axioms are `[propext, Quot.sound]`. DnSpecM2's 616 examples are green; each right side is the object's native outcome. The
red (bf-1023) fails at exactly the predicted step. The misses are a missing import in the first build and the axiom line.

| | log | `saltbuild EXIT` | errors (both orders) | what |
|---|---|---|---|---|
| bf-1021 | `logs/bf-1021.log` | 1 | 3 | Brownfield.DnSpecM2 BUILT (9.9 s, no error); DnSpecM2Ends red, see S1 |
| bf-1022 | `logs/bf-1022.log` | 0 | 0 | Brownfield.DnSpecM2Ends after the import fix; 0 warnings |
| bf-1023 | `logs/bf-1023.log` | 1 | 1 | the red, `attempts/DnSpecM2EndsRed.lean` (audit) |

## Scores
- **S1 FALSE** (green at the SECOND build, not the first). bf-1021 built DnSpecM2, and with it all 616 examples, in
  9.9 s. DnSpecM2Ends failed 3 times: `27:5 unknown tactic` (`split_ifs`; the file imported only Brownfield.DnSpecM2, and
  DnRel1, the template, imports `Mathlib.Tactic.SplitIfs`), `24:14 unsolved goals` (its consequence), and `44:15 Unknown
  identifier le_max_left` (Mathlib's order lemma, not imported). The fix added that import, used core's `Int.le_max_left` and
  `Int.le_max_right`, and closed the empty-list room step by `omega` in place of Mathlib's `sub_zero`. The proof's own steps
  did not change. bf-1022: EXIT=0, 0 errors, 0 warnings, both T10 examples green.
- **S2 PART FALSE.** The target's own two lines read `[propext, Quot.sound]` for `walkM2_isSome` and `walkM2_ends`
  (`DnSpecM2Ends.lean:62:0`, `:63:0`), not the predicted three: no `Classical.choice` (why was not read). It is within the
  build law's three.
- **S3 HOLDS.** bf-1023: EXIT=1, exactly one error, `attempts/DnSpecM2EndsRed.lean:24:6: error: omega could not prove the
  goal`, the last `omega`. Removing the bound's + 1 breaks the proof at the one step that uses the bound. DnSpecM2Ends's T10
  example (green in bf-1022: `dnSpecM2 [1, 97, 0] 3 0 0 (dnBoundM2 0 0 - 1) = none`) shows the mutant statement is FALSE,
  not merely unproved.
- **S4 FALSE.** 3 logs (bf-1021–1023), not 2; within the row's price of 2–5.

## What the proof says, and what it does not
- `walkM2_isSome`: for any fuel n, offset p ≥ 0 and room bound r ≥ 0 with cap − |out| ≤ r and p + 2·r < n, walkM2
  returns. The induction is one `split_ifs` and three closers (a return; a pointer, `j < p`, r kept; a label, r − (b + 1)).
- `walkM2_ends` is about the SPEC (`dnSpecM2`), not T's term. Row 865's port ties it to the term (ENDS) and to v1.1.1
  (`dn_versions_m2`).
- LIMIT, measured (logs/m864-nativeM2.out): the bound is loose. The most iterations any of the 616 cases used is 11; one
  iteration less ends nothing only at src 0, space 0 (19 cases, bound 1). Model check B (logs/cand861-musl-model-checks.out)
  found 0 of 200,616 cases past it. The proof needs only a bound that falls, not the least one.

## FINDING
A hand file written from a template copies its IMPORTS too. Here DnRel1's `import Mathlib.Tactic.SplitIfs` was missing, and
`split_ifs` read as an unknown tactic. Mathlib lemma names (`le_max_left`, `sub_zero`) are not in scope without their import;
core's `Int.` names are.
