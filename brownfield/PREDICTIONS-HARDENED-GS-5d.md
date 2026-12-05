# PREDICTIONS — STATUS-vir row 744 step 5d: X86WitCr with the depth option where it recursed, the map reducible again

Pinned 2026-12-05 by the 176th vir head on local branch `brownfield-layer`, BEFORE the edit below and before any build of it.
GS-5, -5b and -5c are not edited (RESULTS-HARDENED-GS-5, -5b, -5c).

## The edit (X86WitCr.lean only)
1. `HTCr` loses `@[irreducible]` (and its docstring says why); it stays a named definition, `σTCr := ⟨HTCr, …⟩`.
2. `HTCr_lookup` and `dZT` each get `set_option maxRecDepth 200000 in` (the only two declarations that hit the depth limit, in
   bf-574; `HTCr_lookup` again in bf-576).
3. `memTCr`'s two `set_option … in` lines move ABOVE its docstring (bf-576's parse error).
Red 8 is regenerated from the edited object (same needle); its site goes in ADDENDUM 1.

## Predictions
| id | prediction |
|---|---|
| GY1 | `git diff 1a3e8a8 -- Brownfield/S2B/X86WitCr.lean`: only items 1–3 above. `tools/open_census.py` 0 findings; `tools/mk_ground5_red.py --check` EQUAL. |
| GY2 | **GREEN at the first build**: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all nine `#print axioms` within the three; the main side's `#check` (its own block): one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. The compile time is RECORDED, not predicted (bf-574 152 s red; bf-576 625 s red). |
| GY3 | **Red 8**: `saltbuild EXIT=1`, exactly ONE error, at the `decide` of `driverCall_cr`'s `words` arm `| 1, _` (site in ADDENDUM 1). |
| GY4 | The censuses at the final commit: plain **32 GROUNDED, 0 UNGROUNDED, 0 OPEN**; against b5c1835 EXACTLY two whole lines change (`crc32_x86`, `crc32_x86_of_gen`); hardened identical. |
| GY5 | **≤ 2 logs** from bf-577. If GY2 is red again, the step stops there and is handed to the next head with the log's errors, not re-pinned in this head. |

## What would show this file wrong
any other line changing; a depth error at either declaration despite the option; any other error; the red firing elsewhere.

## ADDENDUM 1 — the edit and the red's site (2026-12-05 15:00 PST, at 4519def, before either build)
- GY1 measured: `git diff 1a3e8a8 -- Brownfield/S2B/X86WitCr.lean` changes only items 1–3 (HTCr's attribute and docstring, two
  `maxRecDepth` lines, `memTCr`'s docstring moved below its options). `tools/open_census.py` 0 findings (index 4,825);
  `tools/mk_ground5_red.py --check` EQUAL.
- **Red 8's site** (regenerated): attempts/X86WitCrMutL.lean **:376:74**.
