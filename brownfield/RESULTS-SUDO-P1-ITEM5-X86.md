# RESULTS — STATUS-vir row 705, its last stage: the fix packet's ITEM 5 at the x86 we proved (PREDICTIONS-SUDO-P1-ITEM5-X86, pinned 9dd6c83)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. the pin, with tools/mk_unesc_p1_item5.py, conditional on stage 4 (9dd6c83);
2. Item5X86Up and the red Item5X86UpMutH, written once by the tool, byte-equal to the pin's dry run, committed before any build
   (c36b9e2);
3. bf-410 (green), then bf-411 (the red).

The condition was met before bf-410 ran: its chain started it only after bf-408 (stage 4) read `saltbuild EXIT=0`.

**`Brownfield.S2BX.unesc_item5_x86` is PROVED at the first build** (bf-410: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; Item5X86Up 6.9 s), on `[propext, Classical.choice, Quot.sound]`, as is `unesc_x86_vT`.

**What it says.** For sudo CVE-2021-3156 (D6): on every input that never hits the bug (row 704's domain: no argument `hitsBug`,
and the joined output fits D), every terminating run of the VULNERABLE p1's compiled x86 code and every terminating run of the FIXED
p2's (each through G, at its own x86 layout, code and cpu) returns user_args itself (`pair (bool true) (int 0)`, two words), or
takes S3's resource exit.

**What it does not say.** No x86 theorem here carries a region's contents, so the bytes user_args holds are item 5 at L2 only (row
704's `unesc_item5`). Partial correctness and the resource escape are compile_x86_proved's own; the x86-layout hypotheses stay
parameters.

## Scored
| id | measured | verdict |
|---|---|---|
| PI1 | `unesc_x86_vT` is green on the three axioms: one application of D6's `unesc_x86` at its 37 parsed binders, one `simp only [vOfP, if_pos hSD]`, one `exact`. | **HOLDS** |
| PI2 | `unesc_item5_x86` is green on the three axioms as the anonymous pair of `unesc_p1_x86_value` (39 binders) and `unesc_x86_vT` (38), with no tactic and no new lemma. | **HOLDS** |
| PI3 | 100 lines. **1 build to green** (≤ 2), 2 with the red (≤ 3), `ticket P2`, on committed sources. 0 edits to existing files; one commit of the generated file. | **HOLDS** |
| PI4 | bf-411 (attempts/Item5X86UpMutH.lean, line 46: the simp without `if_pos hSD`) gave `saltbuild EXIT=1` with **ONE error, at :47:13**, "Application type mismatch": the `h` of `exact ⟨mm, h⟩`. 0 errors in unesc_item5_x86 (the audit shows `sorryAx` in unesc_x86_vT and, through it, in unesc_item5_x86; no error is logged there). **The domain's size clause is load-bearing for p2's value.** | **HOLDS** |

## Row 705, whole
| stage | pin → results | builds (first-build green; reds) |
|---|---|---|
| 0a | 2af0f72 → RESULTS-SUDO-P1-CV0 | bf-400 |
| 0b | 27ce716 (+ Addendum 1) → RESULTS-SUDO-P1-CV | bf-401; bf-402, bf-403 |
| 1 | 345cfc4 → RESULTS-SUDO-P1-TYPED | bf-404 |
| 2 | f455305 → RESULTS-SUDO-P1-STATICS | bf-405; bf-406 |
| 3 | a610766 → RESULTS-SUDO-P1-SRC | bf-407 |
| 4 | e1e5b6d → RESULTS-SUDO-P1-X86 | bf-408; bf-409 |
| item 5 | 9dd6c83 → this file | bf-410; bf-411 |

**12 logs** (bf-400..411): 7 green builds, each at its FIRST build, and 5 pinned reds. PRICE-SUDO-ITEM5-X86 priced 13–17 logs. Four
of the five reds landed at their pinned counts and sites. Two predictions MISSED as worded: PV5's pinned line (:275, one off; its
addendum, committed before the run, held) and PX5's count (two pinned on an `obtain`, one measured). PV3's git check, as worded,
listed two appended record files besides cv_port.py. Stage 3's drafts preceded its pin (disclosed).

## Reading
- **Item 5 of the fix packet now stands at both levels:** at L2, the same value triple for p1 and p2 on the domain (row 704,
  `unesc_item5`), and at x86, the same returned value from both compiled runs (`unesc_item5_x86`) *(2026-12-08, O111: from every TERMINATING run, or S3's resource exit, as "What it says" above states)*. Off the domain the claim is
  false for p1 at L2 (row 704's `p1_value_needs_domain`).
- **The B chain took a vulnerable program with no new rule.** The only new tool surface is cv_port's `exclude` key; every Lean step
  reused D6's, m2's or G's shapes. Wall time was the P2 queue (bf-401 waited about 34 minutes); the builds themselves took 1–36 s.

## ADDENDUM 1 (2026-12-08): the price, scored (a non-author read's LOW 1)
evidence's §0 read of row 723 (its LOW 1) found PRICE-SUDO-ITEM5-X86's "13–17 logs" beside this file's "12 logs (bf-400..411)" with
no score, while RESULTS-HARDENED-ZV-2 (HS5) and RESULTS-SUDO-B1-X86J-3 (B1W7) score a log count outside its bound as FALSIFIED.
Under that one rule: **the price, 13–17 logs, is FALSE as worded: 12 logs, one below its lower end** (a miss in the cheap
direction). Re-counted 2026-12-08 from the logs: `brownfield/logs/bf-400.log` … `bf-411.log` are 12 files with 12 `saltbuild EXIT=`
lines. The price's upper end assumed m2's stage-3 spread (three builds at stage 3), and stage 3 went green at its first build. No
theorem and no other score moves.
