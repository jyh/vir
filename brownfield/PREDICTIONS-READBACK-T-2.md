# PREDICTIONS-READBACK-T-2 — STATUS-vir row 804, first program: c-ares 1.12.0's writer at x86 WITH ITS OUTPUT (pinned before its build)

Written 2026-12-06 by the 189th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-774 and bf-775.** The objects
are committed with this file. It is row 803's construction (RESULTS-READBACK-T, 4 of 4 HOLD) on the FIXED writer, by a
program-agnostic generator.

## The objects
- **`tools/mk_x86_out_writer.py`**: row 803's edits, with the value theorem's Transfer call CAPTURED from its source line
  (`rw [(<x>_value_typed …).1] at h`), never retyped. For X86Fj it captured
  `fj_value_typed q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom hbyte σ σf hP hd hw a w σ' hs hwv`.
- **`Brownfield/S2B/X86OutFj.lean`** (68 lines): **`cares_fixed_x86j_out`**, from X86Fj.lean's `cares_fixed_x86j_value`. Its
  done branch adds: for every i < Lq, the CPU's word at q0's cell i is `BitVec.ofInt 64 (put q0 (enc s).1 fq (q0 + i))`.
  `fj_value_typed` proves the same store half as the 1.11.0 writer's (S2B/TransferFj.lean:36).
- **`attempts/X86OutFjMutF.lean`** (67 lines): the OLD contents `fq (q0 + i)` claimed; the proof unchanged.

## Measured before the pin
- Binders: `python3 -I tools/check_binders_same.py Brownfield/S2B/X86Fj.lean cares_fixed_x86j_value
  Brownfield/S2B/X86OutFj.lean cares_fixed_x86j_out` (logs/out-fj-binders.out) reads IDENTICAL, 1,486 characters, with a
  planted control that DIFFERS.
- `cares_fixed_x86j_value` reads GROUNDED in logs/ground-brownfield-x86-hardened-0c14b48.out (line 4), and so does
  `cares_p1_x86j_value` (line 5), the value theorem row 803 extended.

## Predictions
| id | prediction |
|---|---|
| RC1 | bf-774, `PRIO=P2 ./logged-build.sh bf-774 Brownfield.S2B.X86OutFj`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; `cares_fixed_x86j_out` on a subset of `[propext, Classical.choice, Quot.sound]`. |
| RC2 | Grounding by the binder identity above: the closed application that grounds `cares_fixed_x86j_value` discharges every hypothesis of `cares_fixed_x86j_out`. |
| RC3 | bf-775, `PRIO=P2 ./logged-build.sh bf-775 attempts/X86OutFjMutF.lean`: `saltbuild EXIT=1`, exactly ONE error, at **line 62**, column 55 (0-based; `hHq`), the read-back's `put q0 …` against the claimed `fq …`. |
| RC4 | 2 logs (bf-774, bf-775); a third only if RC1 is red. |

## Limits
As PREDICTIONS-READBACK-T: an 8-byte word per cell at the scaled layout; partial correctness; one program. strlcpy, sum_copy
and the unescapes are row 804's later programs. Each first needs its Transfer stage's store half read, because the generator
assumes a writer's `put q0 (enc …)` post.
