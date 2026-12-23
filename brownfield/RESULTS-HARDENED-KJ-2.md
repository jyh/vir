# RESULTS — STATUS-vir row 735 stage 3: the HARDENED count evaluates in range (pinned e37000f)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (e37000f); the two
files derived, committed before any build (0439154); bf-498 (green); ADDENDUM 1 and the red (58e3eeb); bf-499 (the red).

**The hardened count evaluates in-range atoms at every configuration, with NO cell value assumed,** exactly the plain claim
(`cares_count_cvj_srcInRange`: name's region has length Ln ≤ 2⁶⁰, nothing else), and the proof is the plain proof with `vrunRSNJ`
for `vrunRSN`: row 736's stepper took all five poison statements in a second program with no hand step. Row 734's stage 3 for the
size function had cost 5 logs and a new generic file; this one cost 2.

| id | measured | verdict |
|---|---|---|
| HR1 | SrcKj and SrcTypedKj committed byte-equal to the pinned dry run (`cmp` 0 each). | **HOLDS** |
| HR2 | bf-498, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 8 axiom sets, each [propext, Classical.choice, Quot.sound]; `cares_count_cvj_srcInRange`'s statement is the plain one renamed (`diff` of the two statements: none); `kj_srcInRange_typed` likewise. | **HOLDS** |
| HR3 | bf-499 (audit, `hLn` weakened to 2⁶³ in the claim's statement only): `saltbuild EXIT=1`, **ONE error, at :174:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HR4 | 2 logs (bf-498, bf-499) against the bound 3. `git diff --name-only --diff-filter=MDR e37000f^..HEAD` lists 0 files of any kind. | **HOLDS** |

**4 of 4 HOLD.**

## One warning moved
In k10R `vrunRSNJ` closes the final `ret` itself (its `srcR_ret` alternative), so the `all_goals first …` line after it now does
nothing as a whole; in SrcKv only its second alternative did. Every other warning is SrcKv's.

## Where row 735 stands
Stages 0a–3 DONE in 7 logs (bf-493..499) and 1 diagnostic (bf-495), reds included, against PRICE-HARDENED-COUNT's step 2 band of
10–16 for the whole count chain. Left: stage 4 (the x86 application with `hbyte`, X86Kv's pattern; then a closed witness and the
main side if the plain count has them).
