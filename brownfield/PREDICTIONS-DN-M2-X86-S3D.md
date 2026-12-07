# PREDICTIONS-DN-M2-X86-S3D — STATUS-vir row 874, stage S3d: M2's term at stage 3 from its top, and hsrc discharged (pinned before the builds)

Written 2026-12-07 by the 235th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1034 and bf-1035.** The objects
are committed with this file. The stage is PRICE-MUSL-M2-X86-S3's S3d, after S3b (RESULTS-DN-M2-X86-S3B, b4f0ac4d), in v1.1.2's
S3d form (PREDICTIONS-DN-X86-S3D, RESULTS-DN-X86-S3D: 5 of 5). **ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into
base's region within its length.**

## 1. Read before the pin (no Lean)
- `DNV.M2.eDnM2_eq` (GreenDnM2H2.lean:169, spliced by tools/mk_dn_m2_h.py): the closed instance `DNR.eD (DNV.M2.e_m2 en src
  space) base dest` is ONE letOp `ofInt 32 space` and then `.app FatDnM2` of block 0's state (tag 0, space the letOp's `var 0`,
  retval, space.addr, len, j `BitVec.ofNat Width.w32.n 0`, the four offsets 0, the two caps, the poff slots `en` and `src`, the
  trailing 0): v1.1.2's shape at sDn1's 13 slots. So the top steps the letOp by `srcR_mop rfl rfl (inRL_of_noPrim rfl)`,
  normalises by `vnorm DNV.M2.FatDnM2_subst`, and one `jRD` enters S3b's `dnM2_srcR`, its NINE state arguments `_`.
- M2's S12 proved the transfer's three inputs (TransferDnM2: `dnM2_frag_eD`, `dnM2_frag_typed`, `dnM2_lowerT_link`) and left
  `dnM2_compile_noovf`'s `hsrc` open (EnvDnM2.lean:18), in Γ₀'s order [dest, base]: v1.1.2's signatures under the M2 names.
- The bounds `dnM2_srcR` needs come as in v1.1.2's ADDENDUM 1 form: 0 ≤ src ≤ en from `B1 Lbase en src`, en ≤ 65,535 from
  `MsgLen en`, both lengths ≤ 2^60 from the statement's own `hpl : Placed σ`.
- **The planner's population for S3d is empty**: no block lemma is new; S3b's file holds the only budgets.

## 2. The objects
- `tools/mk_dn_m2_s3d.py` (new): tools/mk_dn_s3d.py re-aimed by an EXACT ordered token rename (25 rules, counts printed by a
  scratch script; `Brownfield.SRCDN.` matched 0 because an earlier rule took its two sites), then hand edits: the docstrings,
  the import of GreenDnM2H2 (eDnM2_eq's home), GREEN_STATE at 9 `_`, RED_STATE at M2's nine slots (retval 1), the `--red` cut
  anchor `end Brownfield.SRCDNM2\n` (an escaped `\n` in a Python string, which the rename did not match). Leftovers censused by
  a second needle (`v1.1.2`, `SRCDN[^M]`, `dn_` without M2, `eTyDn[^M]`, `FatDn_`, `e_v2`): only the provenance sentences.
- `Brownfield/S2B/SrcDnM2T.lean` (GENERATED): `SRCDNM2.dnM2_srcInRange`, `S2BS.dnM2_srcInRange_typed` (by
  `ST.srcInRange_transfer`), `S2BE.dnM2_compile` (`dnM2_compile_noovf` with `hsrc` discharged; hypotheses: the three `inRange`s,
  σ well-formed, placed, cells in range, the two lookups, B1, MsgLen).
- `attempts/SrcDnM2TRed.lean` (GENERATED, `--red`): the top theorem alone, its jump state named with retval
  `BitVec.ofNat 32 1` (T's block-0 retval is 0); the tool printed `RED-SITE 30:23` (the last `rfl` on the jump's closing line).
- tools/open_census.py on the dry green with S3b's dry files: 0 findings (3 declarations, 2 named opens).

## 3. Predictions
| id | prediction |
|---|---|
| M3D-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for both files. |
| M3D-2 | **The red first**: bf-1034 `attempts/SrcDnM2TRed.lean`: `saltbuild EXIT=1`, exactly **1** error in both orders, at **30:23** (the jump's SECOND `rfl`: the named state, retval 1, against the term's 0; "Application type mismatch"). The letOp step and `vnorm` before it raise nothing. |
| M3D-3 | bf-1035 `Brownfield.S2B.SrcDnM2T`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **3** axiom lines (`dnM2_srcInRange`, `dnM2_srcInRange_typed`, `dnM2_compile`), each a subset of `[propext, Classical.choice, Quot.sound]`. |
| M3D-4 | 2 logs (bf-1034, bf-1035). |
| M3D-5 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show it wrong
- The jump's `rfl`s failing in the GREEN: the letOp's slot after `vnorm` not meeting `dnM2_srcR`'s `_ : BitVec 32`, or a slot
  `Atom.eval` does not reduce (then the state is named explicitly, by dated addendum).
- An import clash between S3b's stack (SrcDnM2, GreenDnM2H, SrcSel, SrcRW) and S12's (TransferDnM2, EnvDnM2, StaticsDnM2,
  EnvCv) with GreenDnM2H2, never imported together before.
- The red's error at the FIRST `rfl` (30:19) or at `dnM2_srcR`'s application: the elaboration order is not v1.1.2's.

## What it completes
With M3D-3, row 874's stage 3 is DONE: M2's compile theorem holds with no open premise beyond the store's own facts and
DnClaim's B1 and MsgLen. Next is row 875 (X1/X2: `dnM2_x86j_value`, `dnM2_x86j_out`).
