# RESULTS — STATUS-vir row 745, p1's stage 4a: the HARDENED sudo VULNERABLE loop through x86 (pinned 8a3ed35)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (8a3ed35); the object,
committed before any build; bf-597 (green); ADDENDUM 1 and the red; bf-598 (the red).

**sudo 1.9.5p1's vulnerable loop, translated with unwritten reads FAULTING, reaches x86 with its value on the NoBug domain:
`S2BX.unesc_p1_x86j_value` is `unesc_p1_x86_value` plus ONE premise, `hbyte`, by ONE application of G; `#stmt_id` reads it
IDENTICAL to G up to the one allowance.**

| id | measured | verdict |
|---|---|---|
| HP12 | X86Upj byte-equal to the dry run; bf-597, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the statement = the plain one plus the `hbyte` binder (stmt_diff.py); `upj_noFaultPV`, `unesc_p1_x86j_value` on the three axioms; `#stmt_id`: IDENTICAL, the allowance once. | **HOLDS** |
| HP13 | bf-598 (audit): `saltbuild EXIT=1`, **ONE error, at :82:71**, as ADDENDUM 1 placed it. | **HOLDS** |
| HP14 | 2 logs (bf-597, bf-598) against the bound 3. `git diff --name-only --diff-filter=MDR 8a3ed35^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**3 of 3 HOLD.**

## p1 hardened, whole (stages 0a–4a)
| pin | stage | verdicts | logs |
|---|---|---|---|
| UPJ-0 | 0a + 0b (TL, probe, the value on the domain) | 6 / 6 | bf-590, 591 |
| UPJ-1 | 1 + 2 and 3 (y9R budgeted from a pre-pin measurement) | 4 / 5 | bf-592 … 596 |
| UPJ-2 | 4a (X86Upj by G) | 3 / 3 | bf-597, 598 |

9 logs against p1's 5–10. With D6's 10, the row has spent 19 (bf-580..598) of 25–45. Next: the version theorem over D6 and p1
(Item5X86Up's twin: `unesc_x86_vT` and `unesc_item5_x86` hardened), then m2, then witnesses and main sides, then the list.
