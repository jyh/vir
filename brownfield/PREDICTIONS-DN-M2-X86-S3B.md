# PREDICTIONS-DN-M2-X86-S3B — STATUS-vir row 874, stage S3b: M2's 28 block lemmas and two loops at stage 3 (pinned before the builds)

Written 2026-12-07 by the 235th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1031, bf-1032 and bf-1033**; no
Lean was run for this page. The design is PRICE-MUSL-M2-X86-S3's (the outer loop by a lexicographic measure) with the probe's
four points (RESULTS-DN-M2-X86-S3P, 8 of 8 HOLD), and one addition found here (§1). The objects are committed with this file.
**ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.**

## 1. Measured before the pin (no Lean)
- **The derived jump table** (`python3 -I tools/mk_dn_m2_s3b.py --print`, logs/mk-dn-m2-s3b.out, 28 lines; CP1 IDENTICAL to
  TL_dn_expand_m2_mcvj.lean, 65,427 B): every block's targets and each target's new state, read from T's JUMP tuples (15 items:
  the tag, sDn1's 13 slots, the trailing 0). It agrees with logs/block-tree-dn-m2-j.out block for block (28 blocks read whole
  this head). The slot changes: b0 (retval 0, space.addr := space, len −1, j 0; end.addr := end, src.addr := src, p := src,
  dest.addr 0), b1 (space.addr := 256), b4/b8/b12/b17 (retval −1), b9 (j FREE), b10/b23 (len FREE), b13 (p := the WRITTEN
  value `0 + toIntS (sext j)`), b15/b19 (j FREE), b18 (space.addr FREE), b20/b21 (p + 1, dest.addr + 1), b24 (retval := len).
  The caps (base, dest) and end, src (x.12, x.13) are unchanged by every jump; x.6/x.7 copy them (the generator refuses
  otherwise). The generator also CHECKS what the loops assume: b6 → 7, 14 and b26 → 6, b5 → 6, b25 → 26 with their own states;
  b11 → 12, 13 with its own state; b13 → 26 with only p changed, to the written value; b20 → 19 and b21 → 25 with only p and
  dest.addr stepped; b27 no jump.
- **One split added to the re-price's list:** b2's `p = end` (eq on two free ints). The re-price named b7 and b13; M2's
  v1.1.1 layout tests `p = end` in a block of its own, where v1.1.2 tested it at b3's second level (SPLIT there). The split is
  `try`, so if the stepper takes the test itself the line does nothing.
- **The opened-name census** (`tools/open_census.py`): 0 findings over the module (37 declarations) and 0 over the loop file
  (`--dry`, 4 declarations).

## 2. The objects
- `tools/mk_dn_m2_s3b.py` (new), re-aimed from tools/mk_dn_s3b.py (v1.1.2's). DERIVED from T: every jump's target and new state
  (a copy of a slot, a closed constant at plain width, `p + 1`/`da + 1`, a FREE value keyed by (block, slot, block_map's text),
  or b13's WRITTEN p at the stepper's spelling, implicits included); anything else REFUSED rc 5. HAND-WRITTEN in it: the
  regions, the docstrings, `sxBP` before b13's run, the splits (b2, b7, b13), srcR_mopW at b15, b18 and b19, vrunRSNJS at b21,
  `sleY`, `d11R` (b11 DECIDED by cases through sleY, its b13 continuation handed ¬ p ≤ j.toInt), `d27R` (the default, by
  goRRD), and BUDGET. v1.1.2's ghost-iv lemmas d7R/d29R have no twin: M2's outer loop has no counter.
- `Brownfield/S2B/SrcDnM2.lean` (GENERATED): `SRD`, `RD` (−2^60 ≤ p ≤ 2^60, 0 ≤ dest.addr ≤ Ld; M2 has no `dend` slot), `RP`
  (RD with 0 ≤ p, on b15, b16, b18–b21), `goRD`, `goRRD`, `jRD`, `sxB`, `sxBP`, `sleY`, `d27R` and `d0R`–`d26R` in CPS. Section
  hypotheses: base's and dest's lookups, Lb, Ld ≤ 2^60, 0 ≤ src ≤ end ≤ 65,535 (B1 and MsgLen give the last two).
  **BUDGET at the pin:** `set_option maxHeartbeats 400000 in` on d20R and `800000` on d21R. b20/b21 are v1.1.2's b22/b23 CODE
  (the weighted planner reads the pairs identically: price-863 vs price-839), and those are v1.1.2's budgets by its S3B-2p rule
  from MEASURED readings (d22R 236,184, d23R 605,341). A budget carried from a measured twin, disclosed; M3B-2p re-reads it.
- `Brownfield/S2B/SrcDnM2L.lean` (HAND-WRITTEN; its 34 section-argument lists written from one placeholder by a scratch
  substitution): `sxBP_eq` (sxI at the stepper's spelling, by defeq), `d19L` (the copy loop, strong induction on
  (Ld − dest.addr).toNat, its exit hypothesis at every dest.addr ≥ da₀), `d6L` (the outer loop, strong induction on
  `(Ld − da).toNat · 2^62 + (p + 2^60).toNat`: the pointer path back at p' = 0 + toIntS (sext j) with ¬ p ≤ j.toInt, the label
  path back at (p' + 1, da' + 1) with da' ≥ da) and `dnM2_srcR`: block 0's entry in range at EVERY state.
- `attempts/DnM2S3bArm.lean`, **THE ARM** (GENERATED, `--arm --profile`): SrcDnM2.lean's text with b13's bound stated at the
  `signExtend 64` spelling (`sxB`) in place of `sxBP`, namespace Brownfield.SRCDNM2A, and a PROFILE: `set_option Elab.async
  false` after the imports and `#count_heartbeats in` before each of d0R–d26R (27).

## 3. Predictions
| id | prediction |
|---|---|
| M3B-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for SrcDnM2.lean (no flag), attempts/DnM2S3bArm.lean (`--arm --profile`) and logs/mk-dn-m2-s3b.out (`--print`), at the generator's state at the score (an addendum that changes BUDGET scores the arm at this pin's generator, as v1.1.2's ADDENDUM 1 did). |
| M3B-2 | **THE ARM, red FIRST** (built before SrcDnM2.lean is ever built): bf-1031 `attempts/DnM2S3bArm.lean`: `saltbuild EXIT=1`; every error (`:L:C: error` or `^error:`) lies inside d13R (lines 277–289); among them **288:12** (b13's run after its split: base's probe at ix − 1, v1.1.2's 310:12). The total is NOT pinned. |
| M3B-2p | The profile prints **27** readings ("Used N heartbeats"), d0R–d26R. **Predicted:** d20R and d21R read over 180,000 and at most 333,333 and 666,666 respectively (so the rule below gives their pinned budgets again); every other reading but d13R's (a red run) is under 180,000. **The rule (v1.1.2's S3B-2p), fixed now and applied by dated ADDENDUM before bf-1032:** a lemma reading over 180,000 gets `set_option maxHeartbeats N in` through the generator's BUDGET, N = max(400,000, its reading × 1.2 rounded up to the next 100,000); a pinned budget whose reading gives a different N is reset to it; no change ⇒ no addendum. |
| M3B-3 | bf-1032 `Brownfield.S2B.SrcDnM2` (at any addendum's state): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **34** `#print axioms` lines (sxB, sxBP, sleY, goRD, goRRD, jRD, d0R–d27R), each a subset of `[propext, Classical.choice, Quot.sound]`; no declaration times out. |
| M3B-4 | bf-1033 `Brownfield.S2B.SrcDnM2L`, built only after bf-1032 reads EXIT=0: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **4** axiom lines (sxBP_eq, d19L, d6L, dnM2_srcR), each within the three. |
| M3B-5 | **3 logs** (bf-1031, bf-1032, bf-1033); the re-price's S3b estimate was 2–5. |
| M3B-6 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show the design wrong
- d11R red at `sleY`'s premises or its `decide` (the probe's E11 text does not carry over to the frame's region form).
- d13R green at its run but red at the jump: `rfl` ⇒ the written value is not the stepper's term; omega ⇒ the value is not
  sxBP's spelling (the atoms differ, as at v1.1.2's bf-968).
- A green block red at a region omega: b14 → b15 (0 ≤ p from b14's read), b20 → b19 or b21 → b25 (p + 1 ≤ 2^60 and
  dest.addr + 1 ≤ Ld from the probes) ⇒ the region table is wrong there, or the stepper does not leave that fact in context.
- d6L red at a measure omega ⇒ the re-price's lexicographic argument (a paper argument until now) fails as stated: on the
  pointer path (p' < p needs sxBP_eq and b11's fact), on the label path (da' ≥ da carried through the copy loop's exit).
- d19L red at its exit bound (da₀ ≤ da + 1), or dnM2_srcR at a state the generated lemmas do not take.
- **THE ARM green**: the bound came from elsewhere, and b13 does not need sxBP's spelling.
- A timeout under a pinned budget: the rule above, then (at 2× the budget) b21 is cut after its first select (a seat
  card), recorded against M3B-3.

## Not in this stage
S3d: from the top (the `ofInt 32 space` then the jump into the frame) and `dnM2_compile` with the source-range premise
discharged (tools/mk_dn_s3d.py re-aimed).

## ADDENDUM 1 (2026-12-07, after bf-1031 and before bf-1032): M3B-2p's rule, applied
- bf-1031 (the arm) printed 27 readings (bare `Used N heartbeats` lines; 26 attributed by the lemma's own unused-section-variable
  warning just before each, d13R's by position, since its red run printed errors instead). Over 180,000: **d20R 217,041** and
  **d21R 551,817**; every other reading under 180,000 (the largest d9R 124,929; d13R's red run 107,652).
- By the rule: d20R max(400,000, 300,000) = **400,000**, as pinned; d21R 551,817 × 1.2 = 662,180.4, up to **700,000**, so the
  pinned 800,000 is RESET. M3B-2p's own clause "(so the rule below gives their pinned budgets again)" is therefore FALSE for d21R:
  the pin's bound "at most 666,666" was the right upper bound and no lower bound (583,334) was stated. The generator's BUDGET
  now holds {20: 400,000, 21: 700,000}; SrcDnM2.lean regenerated differs from the pin's in exactly one line (357,
  `800000` → `700000`, `diff`).
- **M3B-1 is scored at two generator states:** SrcDnM2.lean and logs/mk-dn-m2-s3b.out at this addendum's; attempts/DnM2S3bArm.lean
  at the pin's (e416e322's tools/mk_dn_m2_s3b.py), since the budget line enters an `--arm` output too and bf-1031 is not rebuilt.
- M3B-3, M3B-4, M3B-5 stand as pinned.
