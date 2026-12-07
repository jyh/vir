# PREDICTIONS-DN-X86-S3B — STATUS-vir row 850, stage S3b: musl __dn_expand's 32 block lemmas and two loops at stage 3 (pinned before the builds)

Written 2026-12-07 by the 216th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-967, bf-968 and bf-969**; no Lean
was run for this page. The design is RESULTS-DN-X86-S3P's five points (the probe, 9 of 13 HOLD), with one correction found here
by reading the rules (§1). The objects are committed with this file. **ASSUMED (B1, T's ONE-REGION rule): end and src are
offsets into base's region within its length.**

## 1. Measured before the pin (no Lean)
- **The derived jump table** (`python3 -I tools/mk_dn_s3b.py --print`, logs/mk-dn-s3b.out, 32 lines; CP1 IDENTICAL to
  TL_dn_expand_fixed_mcvj.lean, 95,549 B): every block's targets and each target's new state, read from T's JUMP tuples. It
  agrees with block_tree's page for dn_v2_j block for block (32 blocks read whole this head). The slot changes are b0 (retval,
  len, i, j 0; end.addr := end, src.addr := src, p := src; dend, dest.addr 0; space.addr := space), b1/b2 (cond := 254 or
  space.addr), b3 (len −1; dend FREE), b5/b10/b14/b19/b30 (retval −1), b6 (i 0), b11 (j FREE), b12/b25 (len FREE), b15 (p
  FREE), b17/b21 (j FREE), b22/b23 (p + 1, dest.addr + 1), b26 (retval := len), b29 (i := the checked i + 2). The caps (base,
  dest) and end, src (x.15, x.16) are unchanged by every jump; x.7/x.8 copy them (the generator refuses otherwise).
- **A design correction, found reading SrcRS (no Lean): p is NOT ≥ 0 at the loop head.** `srcR_iteB` hands its arms no branch
  fact, so b15's then-arm (the guard `0 + ix = 0`) jumps with p := 0 + ix knowing only ix's i32 bounds. One region with 0 ≤ p
  (the plan's) could not discharge that jump. The frame therefore has TWO regions: **RD** (−2^60 ≤ p ≤ 2^60, −2^61 ≤ dend ≤
  2^61, 0 ≤ dest.addr ≤ Ld) on every block that needs one, and **RP** (RD with 0 ≤ p) on the copy path b17, b18, b20–b23 only,
  where b22's and b23's guard `p + 1 = 0` is DECIDED from it (XP9). b16's read of base[p] establishes 0 ≤ p for b17.
- **The opened-name census** (`tools/open_census.py` on the dry module): 0 findings, 40 declarations.

## 2. The objects
- `tools/mk_dn_s3b.py` (new), re-aimed from tools/mk_unesc_w_s3b.py. DERIVED from T: every jump's target and new state (a copy
  of a slot, a closed constant at plain width, `p + 1`/`da + 1`, or a FREE value keyed by (block, slot, block_map's text), taken
  at every value by the target's hypothesis and assigned at the jump by `rfl`); anything else REFUSED rc 5. HAND-WRITTEN in it:
  the regions, the docstrings, `sxBP` before b3's and b15's run, the splits (b3 two levels, b9, b15), srcR_mopW at b17 and b21,
  vrunRSNJS at b23, `d7R` (b7 decided by cases at a ghost iv, i = ofInt 32 iv) and `d29R` (srcR_mop with addNsw2), and `d31R`
  (the default, by goRRD). The generator CHECKS the hand-written lemmas' assumptions against the table (b7 → 8, 30 with its own
  state; b29 → 7 with only i changed; b6 → 7 with i := 0; b31 no jump).
- `Brownfield/S2B/SrcDn.lean` (GENERATED): `SRD`, `RD`, `RP`, `goRD`, `goRRD`, `jRD`, `sxB`, `sxBP` (sxB at the stepper's
  spelling `BitVec.signExtend WPair.p32_64.hi.n x`, design point 1), `d31R` and `d0R`–`d30R` in CPS. Section hypotheses:
  base's and dest's lookups, Lb, Ld ≤ 2^60, 0 ≤ src ≤ end ≤ 65,535 (B1 and MsgLen give the last two).
- `Brownfield/S2B/SrcDnL.lean` (HAND-WRITTEN): `d21L` (the copy loop, strong induction on (Ld − dest.addr).toNat), `d7L` (the
  outer loop, on (end + 1 − iv).toNat at i = ofInt 32 iv; b29's step at iv + 2; every exit the return), `ofInt0_ofNat0` and
  `dn_srcR`: block 0's entry in range at EVERY state.
- `attempts/DnS3bArm.lean`, **THE ARM** (GENERATED, `--arm --profile`): SrcDn.lean's text with b3's and b15's bound stated at
  the `signExtend 64` spelling (`sxB`, the probe's fact) in place of `sxBP`, namespace Brownfield.SRCDNA, and a PROFILE:
  `set_option Elab.async false` after the imports and `#count_heartbeats in` before each of d0R–d30R's docstrings (31).
- No `set_option maxHeartbeats` at this pin (the generator's BUDGET is empty; S3B-2p fixes how it is filled).

## 3. Predictions
| id | prediction |
|---|---|
| S3B-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for SrcDn.lean (no flag), attempts/DnS3bArm.lean (`--arm --profile`) and logs/mk-dn-s3b.out (`--print`), at the generator's state at the score. |
| S3B-2 | **THE ARM, red FIRST** (built before SrcDn.lean is ever built): bf-967 `attempts/DnS3bArm.lean`: `saltbuild EXIT=1`; every error (`:L:C: error` or `^error:`) lies inside d3R (lines 131–148) or d15R (300–312), at least one in each; among them **141:51** (b3's first split: `by hinr` on dest.addr + ix, XP2's goal) and **310:12** (b15's run after its split: base's probe at ix − 1, XP7's goal). The total is NOT pinned (a jump discharge that needs the bound may add one per declaration). |
| S3B-2p | The profile prints **31** readings ("Used N heartbeats"), d0R–d30R. **A rule fixed now, applied by dated ADDENDUM before bf-968:** a lemma reading over 180,000 gets `set_option maxHeartbeats N in` on that one declaration through the generator's BUDGET, N = max(400,000, its reading × 1.2 rounded up to the next 100,000); none over ⇒ no addendum. **Predicted:** d22R and d23R read over 180,000 (their probe readings before any jump discharge: 196,337 and 479,859), so both get one; d11R reads under 180,000 (probe 114,322). |
| S3B-3 | bf-968 `Brownfield.S2B.SrcDn` (at the addendum's state): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **37** `#print axioms` lines (sxB, sxBP, goRD, goRRD, jRD, d0R–d31R), each a subset of `[propext, Classical.choice, Quot.sound]`; no declaration times out. |
| S3B-4 | bf-969 `Brownfield.S2B.SrcDnL`, built only after bf-968 reads EXIT=0: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **4** axiom lines (d21L, d7L, ofInt0_ofNat0, dn_srcR), each within the three. |
| S3B-5 | **3 logs** (bf-967, bf-968, bf-969). |
| S3B-6 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show the design wrong
- A green block red at a jump: omega failing on a region premise ⇒ the region table is wrong there (RD where RP is needed, or a
  fact the stepper does not leave in context); `rfl` failing ⇒ a rendered value is not the stepper's (a constant's spelling).
- A green red at a load's or a split's `hinr` in b3 or b15 ⇒ `sxBP` is not the stepper's spelling there (read it from the goal).
- d7R red at `sx_slt` or d29R at `addNsw2` ⇒ the probe's E7/E29 text does not carry over to the frame's ghost form.
- A loop red: the measure (omega on `Int.toNat`), a hypothesis order, or `ofInt0_ofNat0`'s rewrite.
- **THE ARM green**: the bound came from elsewhere, and design point 1 is not what b3 and b15 need.
- A timeout under a budget the rule set: then b23 is cut after its first select (a seat card), recorded against S3B-3.

## ADDENDUM 1 (2026-12-07, after bf-967 and before bf-968): S3B-2p's rule, applied
- bf-967 printed 31 readings (bare `Used N heartbeats` lines, attributed in order and cross-checked against each lemma's own
  warnings). Over 180,000: **d3R 310,992** (a RED run: the arm's bound at the wrong spelling), **d22R 236,184**, **d23R 605,341**.
  By the rule: d3R 400,000, d22R 400,000, d23R 800,000 (605,341 × 1.2 = 726,409.2, up to 800,000). The generator's BUDGET
  holds exactly these; SrcDn.lean regenerated differs from the pin's by exactly three added `set_option maxHeartbeats N in`
  lines (`diff`), each before its lemma's docstring.
- **S3B-1 is scored at two generator states:** SrcDn.lean and logs/mk-dn-s3b.out at this addendum's; attempts/DnS3bArm.lean at
  the pin's (4ce99bdb's tools/mk_dn_s3b.py), because the budget lines now enter an `--arm` output too and the arm built as
  bf-967 is never rebuilt.
- d3R's reading is a red run's; the green's may be higher or lower. S3B-3 already pins that no declaration times out.

## ADDENDUM 2 (2026-12-07, after bf-968 and before bf-969): S3B-3 red; the helper restated with its implicits
- **bf-968** (`Brownfield.S2B.SrcDn` at ADDENDUM 1's state): `saltbuild EXIT=1`, **10 errors at the SAME ten positions as the
  arm's** (shifted by the module's line numbers: 130:51, 131:12, 136:12 ×4, 136:45 in d3R; 287:12, 288:33, 288:44 in d15R).
  S3B-3 is FALSE as pinned; the stage is not rescored here (RESULTS is).
- **The cause, read from the log, not guessed:** omega's counterexample at 288:33 lists two atoms, `h` and `i`, that PRINT
  identically as `(BitVec.signExtend WPair.p32_64.hi.n s_j).toInt`: one is `sxBP`'s, one the stepper's. The printed form hides
  two implicit widths. VIRL2/Sig2.lean:73 (`.sext p` → `a.signExtend p.hi.n` with `a : BitVec p.lo.n`) and :76 (`.toIntS w` →
  `a.toInt` with `a : BitVec w.n`) give the stepper's term as `@BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n
  WPair.p32_64.hi.n x)`; the pin's `sxBP` elaborated as `@BitVec.toInt WPair.p32_64.hi.n (@BitVec.signExtend 32 … x)`.
- **The fix (one statement, by the generator):** `sxBP` is stated with both implicits explicit, at the form above (still proved by
  `sxB x`, defeq). SrcDn.lean regenerated: the `diff` against ADDENDUM 1's is exactly that docstring and statement (3 lines → 6).
  The arm is not rebuilt: it still differs from the module only in `sxB` against `sxBP` at b3 and b15.
- **Predictions for the rebuild (pinned now):** **S3B-3b** bf-969 `Brownfield.S2B.SrcDn`: `saltbuild EXIT=0`, 0 errors in both
  orders, 0 `sorry`, 37 axiom lines within the three, no timeout. **S3B-4b** bf-970 `Brownfield.S2B.SrcDnL` after bf-969's EXIT=0:
  as S3B-4. **S3B-5b** 4 logs (bf-967 … bf-970); S3B-5's 3 is FALSE by bf-968.

## ADDENDUM 3 (2026-12-07, after bf-970 and before bf-971): S3B-4b red at one line; one lemma moved
- **bf-969** (SrcDn at ADDENDUM 2's state): `saltbuild EXIT=0`, 0 errors, 0 `sorry`, 37 axiom lines each exactly `[propext,
  Classical.choice, Quot.sound]` (S3B-3b as pinned).
- **bf-970** (`Brownfield.S2B.SrcDnL`): `saltbuild EXIT=1`, **1 error**, 131:18 "unsolved goals" in `dn_srcR`'s `H7`: goals named
  `R`, `base`, `dest`, `s_end`, `s_src`, `Lb`, `Ld`, …, the arguments of `ofInt0_ofNat0`. It was declared INSIDE the section,
  whose `include` gave it all fifteen section variables, so `rw [ofInt0_ofNat0]` left each as a goal. d21L and d7L raised no error.
- **The fix:** `ofInt0_ofNat0` moves above `section` (no other change; its name is unchanged).
- **Predictions for the rebuild (pinned now):** **S3B-4c** bf-971 `Brownfield.S2B.SrcDnL`: `saltbuild EXIT=0`, 0 errors in both
  orders, 0 `sorry`; 4 axiom lines (d21L, d7L, dn_srcR within the three; ofInt0_ofNat0 a subset). **S3B-5c** 5 logs (bf-967 …
  bf-971).

## Not in this stage
S3d: from the top (GreenDnJ's term), the typed transfer, and the x86 statement with its source-range premise discharged under
Lb ≤ 2^60 (Ld = space < 2^31 by SpaceOK).
