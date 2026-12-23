# RESULTS-MUSL-M2-VERSIONS — M2 against v1.1.1, one post (STATUS-vir row 865, route step 4), scored against PREDICTIONS-MUSL-M2-VERSIONS (de092636)

**5 of 5 HOLD. `Brownfield.DNV.M2.dn_versions_m2` is proved** (bf-1026, `saltbuild EXIT=0` at the first build, 0 errors in
both orders, 0 warnings, no `sorry`). For every input meeting the caller's contract at which v1.1.1's spec returns r inside
check W's domain (every pointer it follows points back; every label it copies fits the CLAMPED room), v1.1.1's closed
hardened term and M2's meet the SAME post: r's value, dest holding r's cells, base unchanged. Two kernel-decided
counterexamples show each clause is needed. The red controls (bf-1027) fail at exactly the three pinned sites.

| | log | `saltbuild EXIT` | errors (both orders) | what |
|---|---|---|---|---|
| bf-1026 | `logs/bf-1026.log` | 0 | 0 | Brownfield.DnVersionsM2 (4.0 s; 6 s in all) |
| bf-1027 | `logs/bf-1027.log` | 1 | 3 | the controls, `attempts/DnVersionsM2Red.lean` (audit, 3 s) |

## Scores
- **VM1 HOLDS.** bf-1026: EXIT=0 at the FIRST build; `:L:C: error` 0, `error: …:L:C:` 0, `declaration uses 'sorry'` 0,
  warnings in the file 0. `walkM2_of_walk1` and `fits1_of_back1` each closed by one `split_ifs` and the pinned closers.
- **VM2 HOLDS.** The file's own 10 lines all appear: `[propext, Quot.sound]` for walkM2_of_walk1, dnSpecM2_of_dnSpec1,
  fits1_of_back1, dnFitsS1_of_dnBack1; `[propext]` for x4_outside, c_outside, d1_d3_outside; `[propext, Classical.choice,
  Quot.sound]` for dn_versions_m2, dn_versions_D2, dn_versions_D4.
- **VM3 HOLDS.** `dn_versions_m2` at de092636 (DnVersionsM2.lean:119-126): premises `hB : B1`, `hS : SpaceOK`, `hM : MsgLen`,
  `hby : Bytes`, `h1 : DNS.dnSpec1 … n = some r`, `hW : DNS.dnBack1 … n = true`; conclusion `TripleH … (DNR.eD (DNJ.e_v1 en
  src space) base dest) (PostDn … r) ∧ TripleH … (DNR.eD (e_m2 en src space) base dest) (PostDn … r)`: one post.
- **VM4 HOLDS.** bf-1027: EXIT=1, exactly 3 errors, each `Tactic `decide` proved that the proposition … is false`, at `12:73`
  (VR1, X4), `17:86` (VR2, mC: the small `false = true` after `rw [c_back]`), `24:74` (VR3, D1). Nothing else errs, so each
  control's other premises (B1's src ≤ end, v1.1.1's spec returning) are true and the domain is the one that fails.
- **VM5 HOLDS.** 2 logs (bf-1026, bf-1027), within at most 3 and the route's 1–3.

## What the proof says, and what it does not
- The design's domain was one clause short. "v1.1.1 returns, every pointer backward" is FALSE as a theorem: at `mC` (four
  63-byte labels and one of 8, no pointer, space 300) v1.1.1 writes 265 cells inside dest's 300 and returns 266, while M2,
  whose room starts at the clamp, returns −1 (`c_outside`, kernel-decided). The probe measured it first
  (logs/m865-versions-probe.out: the dest-cells reading, 2 exceptions at mC; the clamped reading, 0 exceptions over 1,156
  census and 385,963 random in-domain pairs). Check W did not meet it: W found no backward case where M2 differs, so its
  populations hold no case where v1.1.1 safely writes a name past 256 bytes along backward pointers (a deduction from W's
  zero, not a separate count).
- The pointer clause is needed too: at census EXTRA X4 (a pointer forward to "a", space 10) v1.1.1 returns 2 with every copy
  inside dest; M2 returns −1 (`x4_outside`).
- So M2's packet part 5 can read: *M2 equals v1.1.1 wherever v1.1.1 follows only backward pointers and its name fits 256
  bytes (min(space, 256))*. Outside that, M2 refuses (−1) and v1.1.1 either refuses too, faults (D1), hangs (D3), or, at a
  forward pointer or a name past 256 bytes, returns a value M2 does not.
- `dn_versions_m2` carries v1.1.1's spec `dnSpec1 … n = some r` as a premise (v1.1.1 need not end); M2's side needs nothing
  more (`dnM2_total`, step 3).
- Witnesses: at D2 (census T6) and D4 (census P092) both closed terms meet the post of v1.1.2's spec value. D1 and D3 are
  outside (`d1_d3_outside`); `rD_neg1` (step 3) decides M2 returns −1 there.
- LIMITS: B1 assumed (T's ONE-REGION rule); posts are about T's terms over VIRC, not x86 code; the domain is a Bool along
  v1.1.1's own walk at a fuel, decided per input, not a closed-form description of the inputs.

## Receipts
- Pin de092636: DnVersionsM2.lean, attempts/DnVersionsM2Red.lean, tools/dn_m2_versions_probe.py, the probe's output; unchanged
  at this scoring. Gates over be15fe15..de092636: paths, infra, trailers, prose, claims, each rc 0; `--msg-file` and
  `--body-file` on the pin's message rc 0. open_census 0 findings. 0 home paths in both logs.
- ROW 865 DONE: steps 3 (RESULTS-MUSL-M2-TERM) and 4 (this page), 4 logs in all (bf-1024–1027), within the route's 4–9.
