# RESULTS — STATUS-vir row 734 stage 4a: the HARDENED size function through x86 (PREDICTIONS-HARDENED-ZV-3, pinned 27a86ec)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (27a86ec); X86Zj derived by asserted renames
plus `hbyte`, committed before its build; bf-484 (green); ADDENDUM 1 and the red; bf-485.

**c-ares 1.12.0's size function, translated with unwritten reads FAULTING, is proved through x86:** `cares_size_x86j_value` is
the plain `cares_size_x86_value` (G at the instance, one rewrite by the value) with ONE more premise, `hbyte`, every cell of the
name's region a byte. Every stage of row 722's chain carried the hardened term; the only new proof text in the whole chain is
stage 0b's one step (`letIteT_rule`) and stage 3's generic SrcRJ.

| id | measured | verdict |
|---|---|---|
| HX1 | bf-484: `saltbuild EXIT=0` at the FIRST build, 0 errors, 0 `sorry`; `zj_noFaultPV` and `cares_size_x86j_value` on [propext, Classical.choice, Quot.sound]; the conclusion is the plain one's (DONE with z + 2 as a word, or the resource exit). | **HOLDS** |
| HX2 | bf-485 (audit, `hbyte` dropped from `zj_noFaultPV`'s application): `saltbuild EXIT=1`, **ONE error at :29:87**. The site was derived from the file; a column I first TYPED into the addendum (:29:79) was wrong and corrected before the commit (the idiom law's clause 1, caught in the act). | **HOLDS** |
| HX3 | 2 logs (bf-484, 485) against the bound 3. `git diff --name-only --diff-filter=MDR 27a86ec^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**3 of 3 HOLD.**

## The hardened chain, whole (row 734)
| stage | logs | new proof text |
|---|---|---|
| 0a + 0b (term, value) | 4 | `letIteT_rule` (8 lines) + one `refine` with the byte facts |
| 1 + 2 (typed, statics, transfer) | 2 | none (renames; `hbyte` threaded) |
| 3 (in range) | 5 | generic SrcRJ.lean (`srcR_letE`, `pj_head_ret`, helpers); one step in z1B; NO cell premise |
| 4a (x86) | 2 | none (renames; `hbyte` threaded) |
| **total** | **13** | against PRICE-HARDENED-CHAIN's 9–16; the plain chain took 10 to the same stage (bf-412..421, stage census), 19 with its 3 extra probes, witness and main side |

Not done: the closed witness and the main side for the hardened term (row 725/728's X86WitZv and X86MainZv patterns; the word
run's K changes with the poison statement).
