# RESULTS-DN-S1A — STATUS-vir row 843, S1a: the SPEC of musl v1.1.2's `__dn_expand` against PREDICTIONS-DN-S1A (pin a37c8b0e)

Scored 2026-12-06 by the 208th vir head on local branch `brownfield-layer`. **6 of 6 HOLD.** Every object is green at its first
build, and the control reds exactly as pinned. **B1's ASSUMED contract binds every statement:** `end` and `src` are offsets
into base's region, 0 ≤ src ≤ end = the message's length.

## What is now checked
`Brownfield/DnSpec.lean` states the spec of v1.1.2 as a function of the message: `dnOut msg end src space` is the return
value and dest's `space` cells after the call. Two halves:
- **Lean against native, by the kernel:** for every one of the 611 census cases (dn_census.py's 11 targeted and 600 drawn),
  plus the three witness stores D1/D2/D3, it equals the native binary's output (ASan -O0) by `decide +kernel`.
- **The mirror against native, by a run:** the Python mirror the Lean text was written beside agrees with native on the same
  611 cases.

The spec carries v1.1.2's own iteration bound and clamp, so the census's BOUND and CLAMP outcomes are what it says.

LIMITS:
- The cases are the census's (lengths 1..12 over a 10-byte palette, seed 834, plus the 11 targeted, three of them 256 bytes),
  with space ≥ 0.
- This is the SPEC alone: no statement about T's term is made here. That is S1b's precondition and postcondition, then
  S2–S4.

## Scores
| id | verdict | evidence |
|---|---|---|
| DS1 | HOLD | A fresh `--lean` regeneration into a scratch path is byte-identical to the pinned file (`cmp` rc 0), measured before any build. |
| DS2 | HOLD | bf-948 (`Brownfield.DnSpec`): `saltbuild EXIT=0` (log line 5); `Built Brownfield.DnSpec (9.9s)`; 0 errors in both orders; 0 `sorry`; 0 home paths. The wall from the log's start to its end was 219 s, mostly the queue. |
| DS3 | HOLD (vacuous) | DS2 held, so there was no failure to classify. No resource option was needed beyond the 88 `maxRecDepth` lines in the pin. |
| DS4 | HOLD | bf-949 (`attempts/DnSpecRed.lean`): `saltbuild EXIT=1` (log line 14). Exactly 3 errors, by the alternation and by plain `grep -c error`: lines 12, 15 and 18 (R1, R2, R3). Each is ``Tactic `decide` proved that the proposition …`` (3 of 3). No abort. |
| DS5 | HOLD | 2 logs (bf-948, bf-949), inside S1's priced 2–4. |
| DS6 | HOLD | `git diff --name-only --diff-filter=MDR a37c8b0e^..HEAD` lists 0 files (scored at a37c8b0e, before this file's commit). |

## Next
S1b: the state skeleton from T's layout of `dn_v2_j`, the precondition (B1 stated), the postcondition in `dnOut`'s exact form,
and closed examples at D1/D2/D3. It also measures what each of B1–B4 adds to the typing.
