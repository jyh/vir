# RESULTS — STATUS-vir row 600, stage 4: m2 through the x86 edge, by G, arm (S) (PREDICTIONS-M2-X86, pinned dae17d4)

Scored by the 136th vir head on local branch `brownfield-layer`. Every file was committed before any build that read it:
1. the pin (dae17d4), conditional on stage 3;
2. X86Mv and its red (cd714b8);
3. stage 3 green (bf-332, RESULTS-M2-SRC) with its pinned statement unchanged;
4. bf-334 and bf-335, fired by a chain gated on bf-332's `saltbuild EXIT=0`.

**`Brownfield.S2BX.unesc_m2_x86` is PROVED at the FIRST build** (bf-334: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; X86Mv 1.5 s). `mv_noFaultP` and `unesc_m2_x86` are on `[propext, Classical.choice, Quot.sound]`.
**`STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.unesc_m2_x86: IDENTICAL (the allowance fired 0 time(s))`**, under
`noallow`. This is the first PROGRAM checked that way.

What it says: every terminating ⟶₂ run of m2's typed instance (sudo's unescape loop with BOTH room checks removed) is matched, at
some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to the returned value. The
alternative is S3's resource exit. It holds on the CALLER's sizing alone: from holds a zero byte at some k with k + 1 ≤ Lu. There
is no room check, no size bound beyond `inRange size`, and nothing of user_args's contents. **It does not say WHAT is returned**
(arm (S); G's `valOf w` stands).

## Scored
| id | measured | verdict |
|---|---|---|
| MX1 | `mv_noFaultP` is on the three axioms, with uv_noFaultP's proof text after names. | **HOLDS** |
| MX2 | `unesc_m2_x86` is ONE term: G's application, with NO rewrite and no new S3, chain or composition lemma. G's arguments are exactly the pinned list, including `mv_srcInRange_typed … (by have := hpl fr Lf hfR; omega)` for `Lf ≤ 2⁶⁰`. | **HOLDS** |
| MX3 | Program hypotheses: `inRange size`, `hzc`, the precondition (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) and the two lookups. The store-shape premises (WF, Placed, CellsInR) and the x86 side are unesc_x86's. Nothing of user_args's contents. | **HOLDS** |
| MX4 | `#stmt_id … noallow`: IDENTICAL, allowance 0. | **HOLDS** |
| MX5 | X86Mv 78 ≤ 90 lines; 1 build to green ≤ 2 (2 counting the red); X86Mv, its red and its writer are byte-unchanged since cd714b8. **But** `git diff --name-only --diff-filter=MDR dae17d4..HEAD` lists 2 files, SrcMv.lean and attempts/SrcMvMutM.lean: stage 3's fixes F1 and F2, made after this pin. Those are not stage 4's edits, but the command as worded counts them. | **PART FALSE** (as worded) |
| MX6 | The red (hzc weakened to `k ≤ Lu` at both occurrences): bf-335 `saltbuild EXIT=1`, exactly ONE error, at mv_noFaultP (:25:70, `MV.unesc_m2_cv_safe … hzc`: `k ≤ ↑Lu` where `k + 1 ≤ ↑Lu` is required); unesc_m2_x86 0 errors (its `#stmt_id` still reads IDENTICAL). | **HOLDS** |

## Reading
- **m2 is the SIXTH program through the x86 edge.** It is the first whose x86 theorem carries a CALLER's contract as a hypothesis:
  the program is unsafe in general, safe under its caller's sizing, and the x86 statement says exactly that. The red shows the
  contract is load-bearing at its own boundary: one off-by-one in hzc (the CVE's shape) and the safety half no longer applies.
- **What arm (S) gives up** (SURVEY-S2B-FIFTH Addendum 1): G alone does not name the returned value. A value stage (V) stays open.
- **m2's chain:** 14 runs, bf-322 … bf-335 (inside the survey's 10–17 band). Stages 0a, 0b, 1, 2 and 4 were green at their first
  build; stage 3 at its fourth (RESULTS-M2-SRC: one cut, one ascription).
