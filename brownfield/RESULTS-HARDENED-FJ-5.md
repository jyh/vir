# RESULTS — STATUS-vir row 738, the fixed writer's stage 3: the HARDENED writer evaluates in range (pinned b5dbc56)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (b5dbc56); the two files, committed
before any build (86b5c95); bf-517 (green); ADDENDUM 1 and the red (76f5ce2); bf-518 (the red).

**The hardened writer evaluates in-range atoms at every configuration with NO cell value assumed**, exactly the plain claim
(`cares_fixed_cvj_srcInRange`: name's region has length Ln ≤ 2⁶⁰), and the 466-line proof is the plain one with `vrunRSNJ` for its
33 `vrunRSN`: row 736's stepper took all 14 poison statements in a third program, a 33-block one, with no hand step.

| id | measured | verdict |
|---|---|---|
| HW1 | SrcFj and SrcTypedFj byte-equal to the pinned dry run (`cmp` 0 each). | **HOLDS** |
| HW2 | bf-517, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 12 axiom sets, each [propext, Classical.choice, Quot.sound]; the claim's statement is the plain one renamed (`diff`: none); `fj_srcInRange_typed` likewise. | **HOLDS** |
| HW3 | bf-518 (audit, `hLn` weakened to 2⁶³ in the claim's statement only): `saltbuild EXIT=1`, **ONE error, at :454:34**, as ADDENDUM 1 placed it. | **HOLDS** |
| HW4 | 2 logs (bf-517, bf-518) against the bound 3. `git diff --name-only --diff-filter=MDR b5dbc56^..HEAD` lists 0 files of any kind. | **HOLDS** |

**4 of 4 HOLD.**

## Where the fixed writer stands (row 738)
Stages 0a–3 DONE in 12 logs (bf-507..518), 27 of 27 predictions, every object green at its first build, every red at its placed
site. Left for the fixed writer: stage 4a (X86Fj from X86Fv by tools/mk_cares_count_cvj_s4.py's form: renames + `hbyte` on the
no-fault lemma and the x86 value theorem, passed at its uses). Then the 1.11.0 writer (GreenCaresEncCv, V1, V2, VT; stages 1–4a).
12 of PRICE-HARDENED-WRITERS ADDENDUM 1's 23–41 logs spent.
