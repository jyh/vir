# RESULTS-CARES-WHOLE-S3C-1 — STATUS-vir row 792 S3c-1: the whole's three loops, proved and scored

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3C-1, pinned at
c56e036 before any build of its objects. Object logs: bf-714 (EXIT=1), bf-718 (EXIT=0) and bf-715 (EXIT=1, the red file as
predicted). Design probes, counted apart: bf-713 (before the pin) and bf-716, bf-717 (after bf-714). Every probe ends in `sorry`.

## Verdict: 3 HOLD, 2 FALSE; the loops are proved
c-ares ares_create_query's three loops are proved over its hardened term, each a strong induction in CPS:
- `l1W`, the strlen (W4, b1–b3): GreenCaresSizeCvJ's `z1`, ported.
- `m7W` and `m48W`, the two memsets (W6), from ONE template:
  - the header: b7–b9, 12 zeros at q = 0;
  - the OPT record: b48–b50, 11 zeros after any prefix P.
  - The heap invariant is `put call (P ++ replicate i 0) g` with |P| = q, so both loops write into the label loop's own
    `put call P fq` form (o19W).
- The zeroing blocks `w6W` and `w47W`, and the composites `hdr6W` and `opt47W`.

| id | verdict | the measurement |
|---|---|---|
| WS3C1-1 | **HOLDS** | At the pin, all eight files of the four modes regenerated `cmp` 0. At HEAD (after the fixes below) all eight do again. |
| WS3C1-2 | **FALSE** as pinned | bf-714: `saltbuild EXIT=1`, 3 errors. Two were in `put_rep_snoc` (:38 `Unknown constant Nat.cast_zero`, and :35 the goal it left). One was in `l1W` (:66, its `ite_cases`). After two generator fixes (2231eff), bf-718 is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All ten theorems print axioms within the standard three: `rdUlt` [propext], `toIntS64N` [propext, Quot.sound], the other eight [propext, Classical.choice, Quot.sound]. |
| WS3C1-3 | **HOLDS** | bf-715: `saltbuild EXIT=1`, exactly 3 errors in both orders: `m7W_K13` at :44:16, `l1W_z1` at :90:23 and `m7W_room11` at :112:24. Each is the predicted line. The room mutant is the safety red: with room for 11 bytes the stepper has no rule for the 12th store, so `goWj 9` meets a store. |
| WS3C1-4 | **FALSE** | 3 object logs (bf-714, bf-718, bf-715), not 2. That is inside the priced 2–5. S3 now stands at 7 object logs (bf-709 to bf-712, then these three), plus 3 probes. |
| WS3C1-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR c56e036^..2231eff` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. The fix edited the generator, and the Lean files were regenerated from it. |

## bf-714's two causes, each fixed in the generator
1. **`Nat.cast_zero` is not in scope in this library.** `put_snoc` stores `((0 : Nat) : Int)`, and the stepper's store writes `0`.
   The two agree by defeq, so `put_rep_snoc` ends `exact h`.
2. **A slot key that names nothing.** The layout's slot is `name.addr`. The generator's override key `name_addr` matched no slot,
   so `l1W` was stated over a free `s_name_addr`. The load at `s_name_addr + c` then had no bound, and `vrunVW` stopped there
   silently. The `ite_cases` after it found no `ite`.
   - Probe bf-716 restated the context by hand with `name.addr = 0` and reached the `ite`. Probe bf-717, l1W's own text cut
     after `vrunVW`, showed the stop at the load over `s_name_addr`.
   - The generator now refuses any override key that is not a slot of T's layout.
   - The other six loop and block lemmas carried no error in bf-714.

## What remains of S3, then S4
- The straight-line blocks: b0, b5, b10–b12, b14–b18, b46, b51. (b4, b11, b13, b52–b55 exist as CPS lemmas.) b46 and b51 carry
  stage 3's heartbeat flags.
- Then S4: the claim against `CWS.query`. It composes w0 → l1W → w4 → hdr6W → b10–b18 → o19W (S2), with the exits Hfail and Hok;
  Hok's b46 → opt47W (if max_udp_size ≠ 0) → b51 → w52 → w53 or w54 → w55.
