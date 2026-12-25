# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 3: the writer's SrcInRange (PREDICTIONS-CARES-ENCODE-FIXED-SRC, pinned dba9771)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the probe attempts/SrcFvProbe.lean committed (9ea2a26)
and built (bf-440, `saltbuild EXIT=0`, 8 of 8 blocks green); the pin (dba9771, 15:06:17) with the block map's shapes counted by
script; SrcFv and SrcTypedFv drafted after the pin, the probe's eight lemmas spliced in by script, the pin's ADDENDUM 1 written
and both files committed before any build (a96f42f, 15:12:10); then ONE build, bf-441.

**GREEN at the first build** (bf-441: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; SrcFv 63 s, SrcTypedFv 0.96 s).
`SRCE.cares_fixed_cv_srcInRange` (the writer's closed cap-var instance is in range at every configuration of its ⟶₂ run, on every
store in which name's region has length Ln ≤ 2⁶⁰, q0 FREE) and `S2BS.fv_srcInRange_typed` (the same on S2B's typed instance) are
on the three axioms. **Every premise of S2B's compile_refines_noovf for c-ares 1.12.0's writer is now discharged.**

| id | measured | verdict |
|---|---|---|
| FR1 | `cares_fixed_cv_srcInRange (q0 name) (Ln) (σ) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)`: exactly hf and hLn. No q0 region, no Lq, no cell value, NoZ, zero byte or room. | **HOLDS** |
| FR2 | One block per declaration (33 blocks, f0R … f32R, the loop heads as f8B/f19B/f4B). Each single-successor guard block (2, 13, 15, 24, 26, 29) closes with ONE `exact`, so its guard was decided, not split. The other three guards (18, 25, 31, the probe's `all_goals` text) reach one successor either way, so the proof text cannot show it; the instrument can: vstepRSN's two split rules take a prim-free condition or `not[const]`, and a guard is `eq[t + 1, 0]`, a `.prim`, so it closes only by `srcR_ite_true`/`_false` (decided). The negated and data tests and the state bools close through two alternatives. The `not[cmp]` jump states (f9R, f20R) by jR's default `hinr`. SrcFv imports SrcRN and GreenCaresFixedCv only (no SrcRW): no new generic rule. | **HOLDS** |
| FR3 | f8R by ((Ln : Int) − p).toNat under 0 ≤ p ≤ Ln; f19R by ((Ln : Int) − p).toNat under 0 ≤ m ≤ p ≤ Ln, 0 ≤ t ≤ p + 1; f4R by ((Ln : Int) − m).toNat under 0 ≤ t ≤ m ≤ Ln. No other invariant. | **HOLDS** |
| FR4 | `fv_srcInRange_typed` is one application of `ST.srcInRange_transfer` (stage 2's `fv_frag_eFv'`, `fv_frag_typed`, `fv_lowerT_link`). | **HOLDS** |
| FR5 | 1 build (≤ 3), `ticket P2`, on committed sources; SrcTypedFv 21 lines (≤ 25); no heartbeat option in either file. **SrcFv is 466 lines, over the pinned 420** (recorded in ADDENDUM 1 before the build: the 420 was typed, not derived). | **FAILS as pinned** (the line clause; every other clause holds) |
| FR6 | `git diff --name-status dba9771..HEAD`: two files Added (SrcFv, SrcTypedFv) and the pin Modified by its dated ADDENDUM 1 only; 0 `.lean` files modified, deleted or renamed. Every printed lemma on the three axioms. | **HOLDS** |
| FR7 | Each of the probe's eight lemmas against its copy in SrcFv (namespace aside): 8 of 8 IDENTICAL, by a second script after the splice and again after the rename; all eight green inside SrcFv. | **HOLDS** |

**6 of 7 HOLD; FR5 FAILS as pinned on its line budget.** Disclosed in ADDENDUM 1 before the build: the namespace is `SRCE`, not
the pin's `SRCF`, because tools/open_census.py, run on the drafted files, found `Brownfield.SRCF.SRF` already declared by SrcSf.lean
(sum_copy, row 594), a clash for any module that imports both. The 21 warnings in SrcFv are lints (unused section variables in
blocks that call no section lemma, unreferenced hypothesis names, and the probe's f32R fallback `srcR_ret (by hinr …)` never
executed).

**What this stage shows.** The writer's in-range premise needs nothing about its output buffer: the offset into q0 is bounded by
the offsets into name, through the invariant the L2 safety proof already carried (t ≤ m at the outer loop, t ≤ p + 1 in the copy
loop). The probe-then-pin order cost one build and removed the stage's unknowns before any prediction was written.

**Next:** the re-price gate (PRICE-CARES-ITEM5-X86's order: after this stage 3, re-price the rest from counted logs), then stage 4
(the writer at x86).
