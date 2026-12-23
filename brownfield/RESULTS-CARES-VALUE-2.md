# RESULTS — row 709 step 4, value stage CV2: p2's writer's VALUE (PREDICTIONS-CARES-VALUE-2, pinned at b228c5c)

Scored 2026-12-04 by the 165th vir head on local branch `brownfield-layer`. Proof: Brownfield/GreenCaresV2.lean (356 lines), green
at **bf-374** (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 4 linter warnings, two unused simp arguments and two `<;>`
that could be `;`). Probe bf-370; reds pinned at 161db4c (attempts/CARES-V2-REDS.md) and run as bf-375..376. **Score: 4 of 6
HOLD; CX4 FALSE as written (its method), CX5 FALSE (lines).**

**THE RESULT: `cares_fixed_value` PROVED.** c-ares 1.12.0's writer, over T's unmodified `--movechk` term, from name's first zero at
z, with z < 2^64 and a room of z + 2, returns `retC (enc s)` and leaves q0 holding `(enc s).1`, name unchanged. s is name's bytes
before z, and enc is the RFC 1035 labels with escapes applied and the root, or -1 at an empty label or one over 63 bytes. Axioms
`[propext, Classical.choice, Quot.sound]`.

## Verdicts
| id | verdict | the reading |
|---|---|---|
| CX1 | **HOLDS** | The claim's hypotheses are exactly hz0, hzL, hzero, NoZ, z < 2^64 and hroom. Axioms are the three, for it and for o4V. |
| CX2 | **HOLDS** | `git diff b018b25 HEAD` over GreenCaresSafe, GreenUnescV1, GreenUnesc1, GreenStrlcpy1/2, Stepper and StepperV: 0 lines. `git diff d114b00 HEAD` over GreenCaresV1: 0 lines. c8V and c19V are each used exactly once, in o4V. New: encW, enc, retC, and FIVE helpers (lab_len, labR_le, rd63, lenbyte, ret_ok), within the bound of six; encW's equations are the generated ones, none declared. |
| CX3 | **HOLDS** | The blocks are safety's: 32, 6, 17, 31, 30 and 28 as value lemmas, each taking its premise; v16; o4V at 4 → 5 → 7 → (c8V, v16, c19V) → 27 → 29 or 28; v0V at 0–3. Block 27 is inline in o4V, where safety had a d27; the tests are the same 6 `ite_cases`. z < 2^64 enters o4V's hC64 (the count is at most z, by labR_le) and is read at ONE test, block 16's `len > 63` (rd63 in its two arms, :145 and :148). |
| CX4 | **FALSE as written (its method); the value holds** | `enc [92, 46] = ([1, 46, 0], true)`, length 3 = step 3's NeedC. But `decide` cannot evaluate the well-founded encW: bf-371's error at :56 was "Tactic decide failed". The control is now `simp [enc, encW, lab]`, which is not a kernel evaluation. The prediction said "a kernel control … by decide", so it is scored FALSE as written. |
| CX5 | **FALSE** | **356 lines > 320** (point estimate 240). Builds: **7 ≤ 8** (bf-370 probe, bf-371..373 red, bf-374 green, bf-375..376 reds), each at P2. |
| CX6 | **HOLDS** | A (the bound denied at the 63 read-back, `(by clear hC64; omega)`): `EXIT=1`, ONE error at :145, `omega could not prove the goal`. B (the final zero's rewrite replaced by `skip`): `EXIT=1`, ONE error at :118, an application type mismatch at v31's `exact jC (v32 …`. The predicted axiom lines held: sorryAx on o4V and cares_fixed_value in each red. |

## The design check (run before the pin; committed with this file)
`tools/cares_enc_check.py`, a transcription of lab/encW/enc against cares_xm_native.model in p2's room on cares_native's 5,471
names, gives 0 disagreements (1,957 return -1): logs/t709-enc-check.out. Two mutants were run before the pin: D4 dropped gives 1
disagreement, and the 63 limit at 64 gives 3. They were made by sed in the session's scratch, so they are not committed.

## Disclosures
- **Red builds before the green, and what each needed:**
  - **bf-371, 9 errors.** decide on a well-founded spec; decide refusing a free P; ret_ok's ofNat against retC; block 4's test at i8, not through sext; `subst Out` substituting by the ORIGINAL hOut in the final-zero branch; D4's state carrying retval 0, not the lemma's rv.
  - **bf-372, 3 errors.** A Decidable instance on T's Width form, twice; v31's jump.
  - **bf-373, 2 parse errors.** Mine: a two-line `by` inside parentheses.
- **v31's jump:** the first cut rewrote H with put_snoc (`↑(0 : Nat)`) and failed against the goal's literal `0`. It now rewrites the GOAL. Whether the cast was the cause was not isolated.
- **Unregistered builds:** bf-373 and bf-374 ran for 3–4 seconds each, and both had ended before my registry write found their pids. Neither has an executor row.
- **CX3's reading** counts the two arms of block 16's one test as one place.
