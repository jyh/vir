# RESULTS — STATUS-vir row 738, the fixed writer's stage 0e: VT, the TIGHT value claim, over the HARDENED term (pinned a59e864)

Scored by the 174th vir head on local branch `brownfield-layer`. The order: the pin with its tool (a59e864); the object, committed
before its build (29ed395); bf-513 (green); ADDENDUM 1 and the red (cd53743); bf-514 (the red).

**The hardened writer's tight value claim holds with one premise more.** `FJ.cares_fixed_cvj_value_tight` is the plain
`cares_fixed_cv_value_tight` plus `hbyte`.

| id | measured | verdict |
|---|---|---|
| HT1 | Byte-equal to the dry run (`cmp` 0); bf-513, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `o4T` and `cares_fixed_cvj_value_tight` on [propext, Classical.choice, Quot.sound]; the claim differs from the plain one by exactly the `hbyte` binder (`diff`). | **HOLDS** |
| HT2 | `letIteT` appears 0 times in the file. | **HOLDS** |
| HT3 | bf-514 (audit, c19T's `hbp1` deleted): `saltbuild EXIT=1`, **ONE error, at :79:31**, as ADDENDUM 1 placed it. | **HOLDS** |
| HT4 | 2 logs (bf-513, bf-514) against the bound 3. `git diff --name-only --diff-filter=MDR a59e864^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## The fixed writer's stage 0, WHOLE (RESULTS-HARDENED-FJ-0..3: 6 + 4 + 4 + 4 = 18 of 18)
| file | claim(s) | facts | logs |
|---|---|---|---|
| GreenCaresFixedCvJ (safety) | `cares_fixed_cvj_safe` | 11 | bf-507, 508r |
| GreenCaresFixedCvJV1 | `c8V`, `c19V` | 5 | bf-509, 510r |
| GreenCaresFixedCvJV2 | `cares_fixed_cvj_value` | 6 | bf-511, 512r |
| GreenCaresFixedCvJVT | `cares_fixed_cvj_value_tight` | 9 | bf-513, 514r |

8 logs; every object GREEN at its first build; every red ONE error at its placed site. Each claim is the plain one plus `hbyte`;
the new proof text is 31 one-line byte facts and `hbyte` passed along; no hand step for any of the writer's poison statements in
any file. **Left for the fixed writer:** stages 1–4a (TypedFj, StaticsFj, EnvFj, TransferFj carrying `cares_fixed_cvj_value{,_tight}`
with `hbyte`; SrcFj, SrcTypedFj with `vrunRSNJ`; X86Fj) by the count's tools (tools/mk_cares_count_cvj_{s12,s3,s4}.py as templates).
Then the 1.11.0 writer (GreenCaresEncCv, its V1, V2, VT). 8 of PRICE-HARDENED-WRITERS ADDENDUM 1's 23–41 logs spent.
