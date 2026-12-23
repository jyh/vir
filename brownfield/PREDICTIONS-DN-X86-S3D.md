# PREDICTIONS-DN-X86-S3D — STATUS-vir row 850, stage S3d: musl's term at stage 3 from its top, and hsrc discharged (pinned before the builds)

Written 2026-12-07 by the 217th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-972 and bf-973.** The objects are
committed with this file. The stage is PRICE-MUSL-DN-X86 §3's S3 (S3b's and S3d's generators re-aimed), after S3b
(RESULTS-DN-X86-S3B, 01832f7f), in the W twin's S3d form (RESULTS-UNESC-W-X86-S3D). **Row 846's assumption rides with every
result: ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.**

## 1. Read before the pin (no Lean)
- `DNV.eDn_eq` (GreenDnJ4, S4's splice): the closed instance `DNR.eD (DNJ.e_v2 en src space) base dest` is ONE letOp
  `ofInt 32 space` and then `.app FatDn` of block 0's state (tag 0, space the letOp's `var 0`, retval, space.addr, len, i, j
  `BitVec.ofNat Width.w32.n 0`, the five offsets 0, the two caps, cond 0, the poff slots `en` and `src`, the trailing 0). So
  the top is NOT W's one jump: the letOp steps by `srcR_mop rfl rfl (inRL_of_noPrim rfl)` (`ofIntW` is `rfl`, TLOps.lean:67; a
  constant's `InR₂` is `True`, NoOvfSrcB.lean:25), `vnorm DNV.FatDn_subst` normalises the substitution (S4's `dn_claim` takes
  the same letOp by `mopR` and then `vnorm FatDn_subst`), and one `jRD` enters S3b's `dn_srcR`, its twelve state arguments `_`,
  unified by `rfl`. S3b's section's `s_end`, `s_src` are `en`, `src`; its `hE0 : 0 ≤ en` is `le_trans hS0 hS1`.
- S12 already proved the transfer's three inputs (TransferDn: `dn_frag_eD`, `dn_frag_typed`, `dn_lowerT_link`) and left
  `dn_compile_noovf`'s `hsrc` open (EnvDn.lean:18), in Γ₀'s order [dest, base].
- `dn_srcR` needs Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535. In DnClaim's vocabulary (GreenDnJ.lean:45–52): `B1 Lb en src`
  gives 0 ≤ src ≤ en; `MsgLen en` gives en ≤ 65,535; `SpaceOK Ld space` gives (Ld : Int) = space < 2^31, so Ld ≤ 2^60.
  **Nothing in DnClaim bounds Lb** (B1 bounds en BY Lb): `Lbase ≤ 2^60` is the ONE NEW premise.
- **The planner's population for S3d is empty**: no block lemma is new. S3b's 32 block lemmas and two loops are used unedited;
  the file holds no `set_option maxHeartbeats`.

## 2. The objects
- `tools/mk_dn_s3d.py` (new, re-aimed from mk_unesc_w_s3d.py, which is not edited): writes the file from a hand-written
  template; `dn_compile`'s statement is SPLICED from EnvDn.lean's `dn_compile_noovf` (the `(hsrc : …)` binder line replaced by
  `(hB : B1 Lbase en src) (hS : SpaceOK Ldest space) (hM : MsgLen en) (hLbase : Lbase ≤ 2 ^ 60)`; refused unless each anchor
  occurs once). `--red` writes the top theorem alone with its jump state named explicitly, retval `BitVec.ofNat 32 1` (T's
  block-0 retval is 0), and prints the predicted site from the file's own bytes (`RED-SITE 29:65`, the last `rfl` on the jump's
  closing line, 0-based character column: the rule W's bf-918 measured, re-derived this head on W's red, 25:119 = the index of
  its last `rfl`).
- `Brownfield/S2B/SrcDnT.lean` (GENERATED): `SRCDN.dn_srcInRange` (the closed instance in range on every store whose base and
  dest lengths are ≤ 2^60, 0 ≤ src ≤ en ≤ 65,535), `S2BS.dn_srcInRange_typed` (by `ST.srcInRange_transfer`), `S2BE.dn_compile`
  (`dn_compile_noovf` with `hsrc` discharged; hypotheses: the three `inRange`s, σ well-formed, placed, cells in range, the two
  lookups, B1, SpaceOK, MsgLen, base's length ≤ 2^60).
- `attempts/SrcDnTRed.lean` (GENERATED, `--red`).
- Before the pin: tools/open_census.py on both dry outputs: 0 findings against the tree's index (the one finding per file is the
  pair naming each other inside the dry directory; the red never imports the green).

## 3. Predictions
| id | prediction |
|---|---|
| S3D-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for both files. |
| S3D-2 | **The red first**: bf-972 `attempts/SrcDnTRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders, at **29:65** (the jump's SECOND `rfl`: the named state, retval 1, against the term's 0; a type mismatch, W's "Application type mismatch" kind). The letOp step and `vnorm` before it raise nothing. |
| S3D-3 | bf-973 `Brownfield.S2B.SrcDnT`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **3** axiom lines (`dn_srcInRange`, `dn_srcInRange_typed`, `dn_compile`), each a subset of `[propext, Classical.choice, Quot.sound]`. |
| S3D-4 | 2 logs (bf-972, bf-973). |
| S3D-5 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show it wrong
- The jump's `rfl`s failing in the GREEN: the letOp's slot `BitVec.ofInt Width.w32.n space` (after `vnorm`) not meeting
  `dn_srcR`'s `_ : BitVec 32` by unification, or `vnorm` leaving a slot in a form `Atom.eval` does not reduce; then the state is
  named explicitly (by dated addendum).
- `srcR_mop`'s `rfl`s not closing the `ofInt` step (then `ofIntW` is passed explicitly, `dn_claim`'s form).
- An import clash between S3b's stack (SrcDn, GreenDnJ3, SrcSel, SrcRW) and S12's (TransferDn, EnvDn, StaticsDn, EnvCv),
  never imported together before: an error at an import or a duplicate declaration.
- `omega` not deriving Ld ≤ 2^60 from SpaceOK's two conjuncts (the bound is stated at its literal, S3b's `h60d` form).
- The red's error at the FIRST `rfl` (29:61) or at `dn_srcR`'s application: the elaboration order is not W's.

## What it completes
With S3D-3, row 850's stage 3 is DONE: musl's compile theorem holds with no open premise beyond the store's own facts, DnClaim's
three premises and base's length. Next is X1/X2 (PRICE-MUSL-DN-X86 §3: G and G_mem with dest's read-back).
