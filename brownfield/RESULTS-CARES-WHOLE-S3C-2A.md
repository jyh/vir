# RESULTS-CARES-WHOLE-S3C-2A — STATUS-vir row 792 S3c-2a: the header blocks with an EXACT heap, proved and scored

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3C-2A, pinned at
75d13a1 before any build of its objects. ADDENDUM 1 re-pinned the red file's moved lines after the green and before the red
build (b6bb5a1).

## Verdict: 3 HOLD (WS3C2A-3 through its ADDENDUM 1 restatement), 2 FALSE; the header is proved with an exact heap
`hdrW` steps blocks 10–14 of c-ares ares_create_query's hardened term from the memset's 12 zeros at q = 0 to block 15, in all
four branches (rd × max_udp_size). Its continuation holds the heap
`put call [b0, b1, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] g`, each named byte equal to its spec:
- b0 = id / 256 % 256 and b1 = id % 256 (`qid_hi`, `qid_lo`);
- b2 = (rd = 0 ? 0 : 1) and b11 = (max_udp_size = 0 ? 0 : 1).

These are qbytes' first 12 bytes. The method is general: after each stepper stop, `vfoldP` folds the stepper's
`Function.update` chain back into `put` (`put_set_j`, `put_set_jI`) and reads loads (`put_get_j`); `vrunVWSP` alternates the two.

| id | verdict | the measurement |
|---|---|---|
| WS3C2A-1 | **HOLDS** | At the pin, and again at HEAD after the fixes, every file of the five modes regenerates `cmp` 0. |
| WS3C2A-2 | **FALSE** as pinned | bf-726 was red, then bf-728, bf-729, bf-732, bf-734 and bf-737. bf-738 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`. All eight theorems print axioms within the standard three (`byte8_le`, `byte8_le8`: [propext, Quot.sound]; the rest: [propext, Classical.choice, Quot.sound]). The pin named six; `byte8_le` and `byte8_le8` were added by the fixes. |
| WS3C2A-3' | **HOLDS** | bf-739: `saltbuild EXIT=1`, 8 errors in both orders. `hdrW_rd` has exactly 4, at :32, :34, :42 and :44 ("unsolved goals": the closed byte against the inverted claim). `hdrW_qid` has 4, at :62, :64, :72 and :74 ("Application type mismatch": `qid_hi` against the swapped equation). No error on any other line. |
| WS3C2A-4 | **FALSE** | 7 builds of the green file and 1 of the red file: 8 object logs against 2, over the priced 2–6. Design probes, counted apart: bf-722 to bf-725 (before the pin) and bf-730, bf-731, bf-733, bf-735, bf-736 (after it). |
| WS3C2A-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 75d13a1^..b6bb5a1` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## What the fixes found, each now in the generator
1. **`vrunVWS` lives in `Brownfield.S2B.StepS`** (bf-726): the file now imports it.
2. **A stored byte read back has no bound for the poison join.**
   - Block 11 reads byte 2, which block 10 stored: a closed `(setWidth 8 …).toNat`.
   - The discharge's simp unfolds the width to the literal 8 (with `WPair.lo`, `WPair.hi`, `Width.n` added) and leaves
     `↑(setWidth 8 (Bin.or.ap 0#32 0#32)).toNat ≤ 255`.
   - With `byte8_le8` in the simp set it still does not close (probe 9, bf-736): the cast does not match syntactically. So
     `exact byte8_le8 _` follows the simp, as a fallback to `vomega`.
3. **The QID bytes' implicit source width.** The stepped term's `setWidth` takes `s_id_addr` at a width that is not
   syntactically the lemma's 16, so `simp only [qid_hi, qid_lo]` made no progress (bf-737). H15 now names b0 and b1 by
   equations, and `exact` discharges them with `qid_hi _` and `qid_lo _`. `exact` matches up to defeq.

## What remains of S3c-2, then S4
- **b15–b17** (the "." name test: two name reads, a movechk probe, name.addr + 1) and **b18** (q + 12, a movechk probe on call).
- **b0** (the two out-cells), **b5** (ENOMEM), **b46** (the root 0, type and class: 10 stores, 3 loads, 4 gep-chain probes,
  3 movechk guards) and **b51** (the OPT record: 8 stores, 3 loads, 4 gep-chain probes). b46 and b51 carry stage 3's
  heartbeat flags.
- All of them get exact heaps by the same `vrunVWSP` method. Then S4, against `CWS.query`.
