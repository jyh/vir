# RESULTS — STATUS-vir row 722, the version corollary at x86 (PREDICTIONS-CARES-VERSIONS-X86, pinned 1adf33d)

Scored by the 172nd vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_versions_x86.py (1adf33d,
15:48:57); Item5X86Ev and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before any build
(068c552, 15:49:08); bf-455, then bf-456, each in the foreground on an idle queue (no executor outlived its call).

**`S2BX.cares_versions_x86` is PROVED at the first build** (bf-455: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0
warnings in Item5X86Ev; 1.4 s): row 709's version theorem for c-ares CVE-2016-5180 holds THROUGH THE x86 WE PROVED. Off the bug,
on L2's hypotheses word for word, the compiled 1.11.0 count returns cntK and the compiled 1.11.0 writer in a room of exactly cntK
returns `retC (enc s)`; the compiled 1.12.0 size returns z + 2 and the compiled 1.12.0 writer in that room returns the SAME
`retC (enc s)`; each at its own store and x86 layout, or the resource exit.

| id | measured | verdict |
|---|---|---|
| VX1 | `cares_versions_x86` depends on [propext, Classical.choice, Quot.sound]; three `have`s (L2's lines) and one `exact`; no new lemma. | **HOLDS** |
| VX2 | Item5X86Ev cmp-equal to the dry run (134 lines); L2's 14 shared binders; 100 explicit, 24 implicit; (₁ ∧ ₂) ∧ (₃ ∧ ₄). | **HOLDS** |
| VX3 | 1 build to green, 2 with the red, `ticket P2` on both; inside the price's 2–3 logs; `git diff --name-only --diff-filter=MDR 1adf33d..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| VX4 | bf-456 (audit): `saltbuild EXIT=1`, **ONE error, at :126:54**, `omega could not prove the goal` (the fixed writer's hroom at the count's room); plain `grep -c error` reads 1 beside it. | **HOLDS** |
| VX5 | tools/s2b_stage_census.py: cares_enc stage 4 reads `451 452r 453 454r 455 456r`; neither log is UNCLASSIFIED (population bf-196..bf-456: 261 logs, INFRA 18, UNCLASSIFIED 49). | **HOLDS** |

**5 of 5 HOLD.**

## Row 722, whole: c-ares's item 5 at x86 (PRICE-CARES-ITEM5-X86: ≈ 42–63 logs; ADDENDUM 1 re-priced 44–47)
| function / stage | results file(s) | the x86 theorem |
|---|---|---|
| cares_size_fixed (1.12.0 size) | RESULTS-CARES-SIZE-* | `cares_size_x86_value`: returns z + 2, bits 64 |
| cares_count (1.11.0 count) | RESULTS-CARES-COUNT-* | `cares_count_x86_value`: returns cntK, bits 32 |
| cares_encode_fixed (1.12.0 writer) | RESULTS-CARES-ENCODE-FIXED-* | `cares_fixed_x86_value`: returns retC (enc s) in a z + 2 room |
| cares_encode (1.11.0 writer) | RESULTS-CARES-ENCODE-* | `cares_p1_x86_value` (z + 2 room) and `cares_p1_x86_value_tight` (a tight room) |
| the version corollary | this file | `cares_versions_x86`: the four, each in the room its version sizes |
Logs the census at this commit files under the four programs' stages 0a–4 (bf-412..bf-456; its `extra` rows, row 709's L2 value
files bf-383–385 and bf-389, are not row 722's): cares_sz 10, cares_cnt 10, cares_fix 12, cares_enc 13 = **45 logs**, inside
ADDENDUM 1's 44–47 (which counted the corollary's 2–3) and the first price's 42–63, though the tight variant's 2 logs were not in
either price. Proof builds green at the first build: every stage of all four programs but cares_fix 0b (bf-433, unplanned, the
`encW` collision that tools/open_census.py now catches).

## What it says, and what it does not
- The room is a HYPOTHESIS tied to the size by statement (hqR₂ names cntK, hqR₄ names (z + 2).toNat), as row 709's L2 theorem's
  was: no term runs the size function and passes its return to an allocator.
- No x86 theorem here carries a region's contents: the bytes written are `cares_versions` at L2 only.
- The red is a sizing mismatch at x86's interface: the 1.12.0 writer's x86 theorem takes a room of at least z + 2, and the 1.11.0
  count does not supply one (`z + 2 ≤ cntK` has no proof from L2's hypotheses). It shows the room hypothesis is load-bearing; it is
  not the CVE itself (the 1.11.0 writer overrunning cntK ON the bug, refuted in the term at the witness `\.`, RESULTS-CARES-REFUTE).
