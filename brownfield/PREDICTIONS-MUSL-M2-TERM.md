# PREDICTIONS-MUSL-M2-TERM — M2's term, TOTAL, with no hypothesis beyond the caller's (STATUS-vir row 865; route step 3)

Pinned BEFORE any build of the files below. The object is row 863's (object-MUSL/dn_expand_m2.c; T's hardened term
Brownfield/TL_dn_expand_m2_mcvj.lean, never yet elaborated). The spec and its ending are row 864's (Brownfield/DnSpecM2.lean,
Brownfield/DnSpecM2Ends.lean, green at bf-1022).

## Read before the files (tool runs, no Lean)
- `object-MUSL/dn-m2-blocks-863.out` (row 863): 4 of 28 blocks of M2's term differ from v1.1.1's; 20 and 21 in T's fresh
  binder names only (33→35, 36→38, 37→39).
- `python3 -I tools/block_armdiff.py dn_v1_j:11 dn_m2_j:11`: slot map x.5→x.5, x.6→x.8 (end.addr → p); 2 arms each, 5 of 5
  steps equal under the map, 0 differing. `dn_v1_j:18 dn_m2_j:18`: 1 arm each, A's one step (`JUMP tag=19 { }`) against B's
  two (`letOp v0 m:(chk subNsw 32) [x.3, x.5]`, `JUMP tag=19 { x.3 := v0 }`): space.addr := space.addr − j, checked.
- So the port is v1.1.1's block lemmas under a rename, with u11 (the test reads p) and u18 (one op fact) replaced.

## The objects (this pin)
- **tools/mk_dn_m2_h.py** (375 lines, sha256/16 ed678476caad13e0). `--gen` writes GreenDnM2H.lean from GreenDn1H.lean;
  `--census` derives each rename's count over GreenDn1H.lean (dn_expand_mcvj_body 7, FatDn1_subst 40, FatDn1 13, DlDn1 2,
  TDn1H 93, goRDn1H 2, goDn1H 29, jDn1H 42, dn1_chain 3, dn1_default 2); `--gen` refuses if any survives. `--splice`/`--check`
  splice tools/splice_entry_cv.py's output for M2's term into `eDnM2_eq` (`entry cmp 0`; the output is byte-identical to the
  same tool's output for v1.1.1's term under the same fix name, so the entry prelude is equal, as row 863 read). `--red`
  writes the controls; `--sites` derives each predicted error site from the generated text.
- **Brownfield/GreenDnM2H.lean** (467 lines, sha256/16 b4c9a921137fc2fd; `gen cmp 0`), namespace Brownfield.DNV.M2:
  `e_m2` (M2's closed term), `subNsw32` (block 18's checked `sub nsw i32`, new), the chain and every block lemma u0–u27 in
  CPS. v1.1.1's helpers `someEq slt32 slt256 c256_eq` and its state `sDn1` are OPENED from DNV.One, not copied.
- **Brownfield/GreenDnM2H2.lean** (265 lines, sha256/16 5197507eacea43ef), by hand: `walk6` by induction on walkM2's fuel
  with the room left as an invariant (`sa = cap - |out|`, `|out| ≤ cap`) and NO copy hypothesis; `entry2`; `eDnM2_eq`
  (spliced); `dnM2_claim` (at any fuel where dnSpecM2 returns r); **`dnM2_total`**: on B1, SpaceOK, MsgLen and Bytes alone,
  `∃ r, dnSpecM2 … (dnBoundM2 src space) = some r ∧ TripleH … (DNR.eD (e_m2 en src space) base dest) (PostDn … r)`;
  `rD_neg1` (M2 returns −1 at D1 and D3) and the witnesses `dnM2_witness_D1`, `dnM2_witness_D3`.
- **attempts/DnM2HRed.lean** (261 lines, sha256/16 1ae1ea38fdbfd6d2; `red cmp 0`): R1 walk6 with `cap ≤ Ld + 1`; R2 walk6 with
  v1.1.1's reading of slot space.addr (`sa = cap`); R3 block 11's two branch facts stated against end (`EA ≤ jn`), p's bounds
  kept, M2's proof text.
- open_census over GreenDnM2H and GreenDnM2H2: 0 findings (13 and 3 named opens). 0 home paths in the four files.

## Predictions (each scored HOLD / FALSE against the logs)
- **MT1** `PRIO=P1 bash logged-build.sh bf-1024 Brownfield.GreenDnM2H2` (it builds TL_dn_expand_m2_mcvj and GreenDnM2H on
  the way): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders (`:L:C: error` and `error: …:L:C:`), no
  `declaration uses 'sorry'`.
- **MT2** In bf-1024 every axiom line of the two files' own `#print axioms` (15 in GreenDnM2H, 8 in GreenDnM2H2: 23 distinct
  declarations) reads a subset of `[propext, Classical.choice, Quot.sound]`, and all 23 appear.
- **MT3** `dnM2_total`'s statement (`DnTotalM2H`) has exactly the four hypotheses B1, SpaceOK, MsgLen, Bytes: v1.1.1's two
  (`dnSpec1 … = some r`, `dnFitsS1`) are gone. Read from the file at the green sha.
- **MT4** `PRIO=P1 bash logged-build.sh bf-1025 attempts/DnM2HRed.lean`: `saltbuild EXIT=1` with exactly SEVEN errors, each
  `omega could not prove the goal`, at the sites `--sites` derives (line:col, 0-based col as Lean prints):
  R1 `94:36` (hDL, the copy's bound); R2 `201:81` (the label test's `if_neg`: the room left is not the clamped space),
  `208:36` (hDL), `227:32` (the recursive call's |out'| ≤ cap), `227:57` (its sa' = cap); R3 `255:104` and `257:105` (each
  arm's branch fact: M2's term tests j against p, not end). Nothing else in the file errs.
- **MT5** At most 4 logs for MT1–MT4 (the route priced step 3 at 3–6).

## What would show this wrong
A green that needs a hypothesis beyond the four; an axiom outside the three; a red at any other site or with an eighth error;
an R3 that is green (the term would not read p at block 11).

## Not in this pin
Route step 4, `dn_versions_m2` (M2 = v1.1.1 on check W's domain), is a separate pin after MT1. Note for it, read while writing
this one: check W's domain must carry v1.1.1's COPY clause against the CLAMPED room (min(space, 256)), not dest's own cells:
where space > 256 and v1.1.1 writes a name of 257..space bytes safely, M2 refuses it (its room starts at 256). Check W counted
no exception on the census or the random 200,000, so neither population holds such a case with backward pointers only (W
would have counted it); it is a reading of the two specs' texts, not yet a measurement.
