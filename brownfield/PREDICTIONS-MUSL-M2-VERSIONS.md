# PREDICTIONS-MUSL-M2-VERSIONS — M2 against v1.1.1, one post (STATUS-vir row 865; route step 4)

Pinned BEFORE any build of the files below. Step 3 is green (RESULTS-MUSL-M2-TERM, be15fe15: `dnM2_claim`, `dnM2_total`).
v1.1.1's claim is row 860 P5c's (`Brownfield.DNV.One.dn1_claim`, GreenDn1H2).

## The domain, corrected before the pin
The design's step 4 reads check W's domain as "v1.1.1 returns, every pointer backward". As a theorem that is FALSE: where
space > 256 and v1.1.1 writes a name of 257..space bytes inside dest, M2 refuses it (its room starts at the clamp, 256). So
the domain here has two clauses along v1.1.1's own branches (`DNS.back1`): every pointer it FOLLOWS points before itself, and
every label it copies keeps |out| + b + 1 ≤ the CLAMPED room. It is fits1's text with room := cap, plus the pointer clause.

## Measured before the pin (no Lean): tools/dn_m2_versions_probe.py → logs/m865-versions-probe.out
- The theorem's mirror (dn_spec.py's `spec1`, `specM2`; the probe's `back1`), at the fuels dnBound and dnBoundM2: on
  musl_fix_candidates' census + EXTRA (616 cases) v1.1.1 returns at 1,199 (case, fuel) pairs, 1,156 of them inside the domain,
  **0 exceptions**; on its random 200,000 (seed 861) 394,433 and 385,963, **0 exceptions**.
- The rejected reading (copies against dest's cells, `room=space`) at the constructed case mC (four 63-byte labels and one of
  8, space 300): 2 pairs inside, **2 exceptions**. Under the clamped room: 0 inside.
- The closed facts this pin states, each read there: D1 and D3 outside (`back1` False at both fuels); D2 and D4 inside (True
  at dnBound); X4: spec1 (2, 2 cells), specM2 (−1, 0), fitsS1 True, back1 False; mC: max byte 97, spec1 (266, 265 cells),
  specM2 (−1, 256), fitsS1 True, back1 False.

## The objects (this pin)
- **Brownfield/DnVersionsM2.lean** (215 lines, by hand). Namespace Brownfield.DNS: `back1`, `dnBack1`, `walkM2_of_walk1` (by
  induction on fuel: one `split_ifs` over walk1, back1 and walkM2, four closers), `dnSpecM2_of_dnSpec1`, `fits1_of_back1`.
  Namespace Brownfield.DNV.M2: `dnFitsS1_of_dnBack1` (the domain gives v1.1.1's own COPY hypothesis); **`dn_versions_m2`**:
  on B1, SpaceOK, MsgLen, Bytes, `dnSpec1 … n = some r` and `dnBack1 … n = true`, v1.1.1's closed term AND M2's meet the SAME
  post `PostDn … r`; `x4_outside`, `c_outside`, `c_back`, `d1_d3_outside` (kernel-decided facts); witnesses `dn_versions_D2`,
  `dn_versions_D4` (r = v1.1.2's spec value there, as row 860's witnesses).
- **attempts/DnVersionsM2Red.lean** (26 lines, by hand): `dnSpecM2_of_dnSpec1` applied OUTSIDE its domain, every other premise
  true: VR1 X4, VR2 mC (the domain premise by `rw [c_back]; decide`, so the failing decision is the small `false = true`),
  VR3 D1.
- **tools/dn_m2_versions_probe.py** (142 lines) and its output above. open_census over both Lean files: 0 findings. 0 home
  paths in the four files.

## Predictions (each scored HOLD / FALSE against the logs)
- **VM1** `PRIO=P1 bash logged-build.sh bf-1026 Brownfield.DnVersionsM2`: `saltbuild EXIT=0` at the FIRST build, 0 errors in
  both orders, no `declaration uses 'sorry'`.
- **VM2** The file's own 10 `#print axioms` lines all appear, each a subset of `[propext, Classical.choice, Quot.sound]`.
- **VM3** `dn_versions_m2`'s statement has exactly six premises (B1, SpaceOK, MsgLen, Bytes, v1.1.1's spec returns r, the
  domain) and ONE `PostDn … r` for both terms. Read from the file at the green sha.
- **VM4** `PRIO=P1 bash logged-build.sh bf-1027 attempts/DnVersionsM2Red.lean`: `saltbuild EXIT=1` with exactly THREE errors,
  each `Tactic `decide` proved that the proposition … is false`, at `12:73` (VR1), `17:86` (VR2), `24:74` (VR3) (0-based
  columns, as Lean prints; derived from the file by the last `decide` on each application line). Nothing else errs: every
  other premise there is true.
- **VM5** At most 3 logs for VM1–VM4 (the route priced step 4 at 1–3).

## What would show this wrong
A green that needs a premise beyond the six; an axiom outside the three; a red at any other site, a fourth error, or a red
whose other premises fail (then the control does not isolate the domain).
