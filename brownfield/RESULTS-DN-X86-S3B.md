# RESULTS-DN-X86-S3B — STATUS-vir row 850, stage S3b: the whole of musl __dn_expand's hardened term in range at stage 3

Scored 2026-12-07 by the 216th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-X86-S3B (pin 4ce99bdb, before
bf-967; ADDENDA 1 at 2f574299, 2 at 6e198df4, 3 at 8bd2a01e, each committed before the build it predicts). **ASSUMED (B1, T's
ONE-REGION rule): end and src are offsets into base's region within its length.**

## Verdict: `dn_srcR` PROVED; of the pin's 7 predictions, 4 HOLD, 2 FALSE, 1 superseded; the addenda's 5, 3 HOLD and 2 FALSE
`Brownfield.SRCDN.dn_srcR` (S2B/SrcDnL.lean): for every state, block 0's entry of musl v1.1.2 `__dn_expand`'s hardened term is in
range (`SrcInRange`) on every store whose region map R gives base and dest lengths Lb, Ld ≤ 2^60, when 0 ≤ src ≤ end ≤ 65,535
(B1 and MsgLen). Its 32 block lemmas (S2B/SrcDn.lean) are GENERATED from T's term; the two loops are strong inductions (the copy
loop on Ld − dest.addr, the outer loop on end + 1 − iv at the ghost counter i = ofInt 32 iv). Three declarations carry a disclosed
budget, set by the pin's rule from the arm's profile: d3R and d22R 400,000, d23R 800,000.

| id | verdict | evidence |
|---|---|---|
| S3B-1 | **HOLDS** | Fresh regenerations into scratch after bf-971: SrcDn.lean (no flag) and logs/mk-dn-s3b.out (`--print`) at ADDENDUM 2's generator, and attempts/DnS3bArm.lean (`--arm --profile`) at the pin's generator (4ce99bdb's, run from a temporary copy beside it, then deleted): `cmp` 0 each (ADDENDUM 1's two-state reading). |
| S3B-2 | **HOLDS** | bf-967 THE ARM, built before the module: `saltbuild EXIT=1`, **10** errors (`:L:C: error` 10, `^error:` 0; the module builds print the other order), all in d3R (7: 141:51, 142:12, 147:12 ×4, 147:45) and d15R (3: 310:12, 311:33, 311:44), none elsewhere; both pinned positions among them. 103 s. |
| S3B-2p | **HOLDS** | 31 bare readings, attributed in order (29 cross-checked against each lemma's own warning). d22R 236,184 and d23R 605,341 over 180,000 as predicted; d11R 134,321 under. Also over, NOT predicted: d3R 310,992, a red run's reading. The rule set d3R 400,000, d22R 400,000, d23R 800,000 (ADDENDUM 1). |
| S3B-3 | **FALSE** | bf-968 (`Brownfield.S2B.SrcDn` at ADDENDUM 1): `saltbuild EXIT=1`, 10 errors at the arm's ten positions. The pin's `sxBP` and the stepper's term PRINT alike, `(BitVec.signExtend WPair.p32_64.hi.n x).toInt`, and differ in two hidden implicit widths: omega listed them as two atoms (ADDENDUM 2). |
| S3B-3b | **HOLDS** | bf-969 (ADDENDUM 2: `sxBP` as `@BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x)`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, no timeout; 37 axiom lines, each exactly `[propext, Classical.choice, Quot.sound]`. 97 s. |
| S3B-4 | **NOT RUN as numbered** | Its precondition (S3B-3's EXIT=0) never held; superseded by S3B-4b. |
| S3B-4b | **FALSE** | bf-970 (`Brownfield.S2B.SrcDnL`): `saltbuild EXIT=1`, 1 error, 131:18 in dn_srcR: `ofInt0_ofNat0`, declared inside the section, took the fifteen section variables from `include`, and `rw` left them as goals (ADDENDUM 3). |
| S3B-4c | **HOLDS** | bf-971 (ADDENDUM 3: the lemma above the section): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 2 s. 4 axiom lines: d21L, d7L, dn_srcR the three; ofInt0_ofNat0 `[propext]` (a subset). |
| S3B-5 | **FALSE** | 5 logs, not 3 (bf-967 … bf-971). |
| S3B-5b | **FALSE** | 5, not 4 (bf-970's red). |
| S3B-5c | **HOLDS** | 5 logs. |
| S3B-6 | **HOLDS** | `git diff --name-only --diff-filter=MDR 4ce99bdb^..HEAD`: 0 files (control: `--diff-filter=A` lists the stage's 10 added files), measured before this file's commit. |

## What the arm and the reds say
- The sext bound is load-bearing at exactly b3 and b15, the two places the probe read (XP2, XP7): with it at the wrong spelling
  the module reds at those ten positions and nowhere else, in the arm and in bf-968 alike.
- **A printed spelling is not a spelling.** RESULTS-DN-X86-S3P read the stepper's sext as `BitVec.signExtend WPair.p32_64.hi.n x`
  from a goal; that print hides two implicit widths (signExtend's source, toInt's width), and omega keys atoms on the full term.
  The exact form came from VIRL2/Sig2.lean:73 and :76 (the ops' definitions), and bf-969 confirms it: with only that statement
  changed, all ten errors went.
- The pre-pin correction (§1 of the pin: two regions, because `srcR_iteB` hands its arms no branch fact) held: no jump discharge
  red on a region premise in any build.

## Limits
- Stage 3 only: Int arithmetic in range, not memory safety and not the value (the value is row 846's `dn_claim`).
- `dn_srcR` is not yet instantiated: S3d discharges the noovf instance's open source-range premise from it at the typed instance,
  under Lb ≤ 2^60 (a new premise beside DnClaim's; Ld = space < 2^31 by SpaceOK) and B1, MsgLen.
  **[CORRECTED 2026-12-07, RESULTS-DN-X86-S3D ADDENDUM 1: both length bounds follow from the compile theorem's own
  `Placed σ` (S2B/LoaderB.lean:19), so neither is a new premise; S3d needs only 0 ≤ src ≤ end ≤ 65,535 beyond the store's facts.]**
- Three budgets are disclosed exceptions to a seat card, set by a rule fixed before the measurement.

## Disclosed
- Two of my reds: the helper's implicits (bf-968) and a lemma placed inside an `include` section (bf-970). Each was diagnosed from
  its log and fixed by one statement under a dated addendum before the next build.
