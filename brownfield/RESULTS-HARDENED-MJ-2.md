# RESULTS — STATUS-vir row 745, m2's stage 4a: the HARDENED m2 mutant through x86 (pinned 5b1fcec)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (5b1fcec); the
objects, committed before any build; bf-607 (green); ADDENDUM 1 and the red; bf-608 (the red).

**The m2 mutant, translated with unwritten reads FAULTING, reaches x86 under the caller's sizing (`S2BX.unesc_m2_x86j`) and with its
value (`unesc_m2_x86j_value`), each the plain claim plus ONE premise, `hbyte`; both read IDENTICAL to G by `#stmt_id`, with the
plain files' allowance counts.**

| id | measured | verdict |
|---|---|---|
| HM12 | Both files byte-equal to the dry run; bf-607, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; both statements = the plain ones plus the `hbyte` binder (stmt_diff.py); the four theorems on the three axioms; `#stmt_id` IDENTICAL with allowance 0 (X86Mj, `noallow`) and 1 (X86MjV), as the plain files. | **HOLDS** |
| HM13 | bf-608 (audit): `saltbuild EXIT=1`, **ONE error, at :78:62**, as ADDENDUM 1 placed it. | **HOLDS** |
| HM14 | 2 logs (bf-607, bf-608) against the bound 3. `git diff --name-only --diff-filter=MDR 5b1fcec^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**3 of 3 HOLD.**

## The sudo trio hardened, through x86 (row 745 so far)
| program | pins | verdicts | logs | x86 theorems |
|---|---|---|---|---|
| D6 (1.9.5p2's fix) | UJ-0..3 | 19 / 21 | bf-580..589 (10) | `unesc_x86j` |
| p1 (1.9.5p1, vulnerable) | UPJ-0..2 | 13 / 14 | bf-590..598 (9) | `unesc_p1_x86j_value` |
| version theorem | VUJ-1 | 2 / 3 | bf-599, 600 (2) | `unesc_x86j_vT`, `unesc_item5_x86j` |
| m2 (the mutant) | MJ-0..2 | 14 / 14 | bf-601..608 (8) | `unesc_m2_x86j`, `unesc_m2_x86j_value` |

29 logs (bf-580..608) against the price's 25–45. Every claim is its plain twin plus `hbyte`; the only proof text the hardening
added is 20 one-line byte facts at L2 and two disclosed heartbeat budgets (D6's `y12R`, p1's `y9R`, each measured). Not done: the
closed witnesses and main sides of the hardened sudo headlines (X86WitUn's twin), and the hardened headline list regenerated.
