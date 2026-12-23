# RESULTS — STATUS-vir row 735 stage 4a: the HARDENED count through x86 (pinned 08e989d)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (08e989d); X86Kj
derived, committed before its build (5f48706); bf-500 (green); ADDENDUM 1 and the red (316bb05); bf-501 (the red).

**c-ares 1.11.0's count function, translated with unwritten reads FAULTING, is proved through x86:** `cares_count_x86j_value` is
the plain `cares_count_x86_value` (G at the instance, one rewrite by the value) with ONE more premise, `hbyte`, every cell of the
name's region a byte. Over the whole count chain (stages 0a–4a) the new proof text is the five byte facts of stage 0b; every other
change is a rename, a stepper name (`vrunVJ`, `vrunRSNJ`), or `hbyte` passed along.

| id | measured | verdict |
|---|---|---|
| HQ1 | X86Kj byte-equal to the dry run (`cmp` 0); bf-500, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the statement differs from the plain one (names normalised) in exactly the `hbyte` binder (`diff`), the conclusion unchanged; `kj_noFaultPV` and `cares_count_x86j_value` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HQ2 | bf-501 (audit, `hbyte` dropped from `kj_noFaultPV`'s application): `saltbuild EXIT=1`, **ONE error, at :30:86**, as ADDENDUM 1 placed it. | **HOLDS** |
| HQ3 | 2 logs (bf-500, bf-501) against the bound 3. `git diff --name-only --diff-filter=MDR 08e989d^..HEAD` lists 0 files of any kind. | **HOLDS** |

**3 of 3 HOLD.**

## Where row 735 stands
Stages 0a–4a DONE in 9 logs (bf-493..501, reds included) and 1 diagnostic (bf-495), against PRICE-HARDENED-COUNT's step 2 band of
10–16 for the whole count chain; every pinned red fired once at its placed site (HK6, HJ4, HR3, HQ2). Not done: a closed witness of
`cares_count_x86j_value` (the plain count is grounded only through row 727's versions witness, so a count-only witness or the
hardened versions composition is the next design choice), and the writers (PRICE-HARDENED-COUNT step 3).
