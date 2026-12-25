# RESULTS-MUSL-M2-TERM — M2's term, TOTAL (STATUS-vir row 865, route step 3), scored against PREDICTIONS-MUSL-M2-TERM (d9e11a2c)

**5 of 5 HOLD. `Brownfield.DNV.M2.dnM2_total` is proved** (bf-1024, `saltbuild EXIT=0` at the first build, 0 errors in both
orders, 0 warnings, no `sorry`). For every base region of bytes holding a message (B1: 0 ≤ src ≤ end ≤ its length; end ≤
65,535) and every dest region of exactly `space` cells (an i32 ≥ 0), M2's spec returns some r at `dnBoundM2`, and M2's closed
hardened term RETURNS r's value, leaving dest holding r's cells over its old contents and base unchanged (`TripleH`: no fault,
every return meets the post, and a return exists). No other hypothesis: v1.1.1's two (`dnSpec1 … n = some r`, its spec ENDS;
`dnFitsS1`, its own COPY clause) are theorems for M2. The red controls (bf-1025) fail at exactly the seven pinned sites.

| | log | `saltbuild EXIT` | errors (both orders) | what |
|---|---|---|---|---|
| bf-1024 | `logs/bf-1024.log` | 0 | 0 | Brownfield.GreenDnM2H2 (built TL_dn_expand_m2_mcvj 5.8 s, GreenDnM2H 5.6 s, GreenDnM2H2 1.8 s; 14 s in all) |
| bf-1025 | `logs/bf-1025.log` | 1 | 7 | the controls, `attempts/DnM2HRed.lean` (audit) |

## Scores
- **MT1 HOLDS.** bf-1024: EXIT=0 at the FIRST build; `:L:C: error` 0, `error: …:L:C:` 0, `declaration uses 'sorry'` 0,
  `: warning` 0. This was the first elaboration of M2's term file (row 863 ran no Lean).
- **MT2 HOLDS.** The two files' own `#print axioms` lines name exactly 23 distinct declarations (15 + 8), 20 reading
  `[propext, Classical.choice, Quot.sound]` and 3 `[propext]` (`dnM2_chain`, `eDnM2_eq`, `rD_neg1`). The log's other 350 distinct
  axiom lines are lake's replay of modules in the import graph, not this pin's.
- **MT3 HOLDS.** `DnTotalM2H` at d9e11a2c (GreenDnM2H2.lean:201-206): `B1 Lb en src → SpaceOK Ld space → MsgLen en →
  Bytes base Lb fb → ∃ r, DNS.dnSpecM2 … (DNS.dnBoundM2 src space) = some r ∧ TripleH … (DNR.eD (e_m2 en src space) base
  dest) (PostDn … r)`. Four hypotheses, all the caller's.
- **MT4 HOLDS.** bf-1025: EXIT=1, exactly 7 errors, each `omega could not prove the goal`, at `94:36` (R1), `201:81`,
  `208:36`, `227:32`, `227:57` (R2), `255:104`, `257:105` (R3): the sites `--sites` derived, column for column. Nothing else
  errs. What each says: R1, the copy stays inside dest only because the room is at most dest's length; R2, read as v1.1.1
  reads it (the clamped space, never decremented) the slot does not keep a label inside dest, nor the walk's invariant; R3, M2's
  term tests a pointer against p, so a branch fact stated against end does not follow.
- **MT5 HOLDS.** 2 logs (bf-1024, bf-1025), within at most 4 and the route's 3–6.

## What the proof says, and what it does not
- The port is mechanical where the term is: tools/mk_dn_m2_h.py writes GreenDnM2H from v1.1.1's GreenDn1H by ten counted,
  token-bounded renames (`--census`: 233 occurrences in all), opens v1.1.1's four helpers and its state `sDn1` instead of
  copying them, and replaces the two blocks whose STEPS differ (row 863's block map, block_armdiff on 11 and 18). Blocks 20 and
  21 (binder names only) needed no change: no proof text names a binder. `gen cmp 0`.
- The one new op fact is `subNsw32` (block 18's checked `space -= j`). The one new idea is the walk's invariant: slot
  space.addr holds the ROOM LEFT, `sa = cap − |out|` with |out| ≤ cap. Block 16's test (`j > space`, unchanged text) then keeps
  every copy inside dest by the term's own arithmetic, and v1.1.1's COPY hypothesis disappears.
- ENDS is row 864's `walkM2_ends` (term-free), joined here through `dnM2_claim` (any fuel at which the spec returns).
- Closed witnesses: at D1 (census T1, where v1.1.1 writes past dest) and D3 (census T2, a pointer to itself, where v1.1.1
  hangs) the claim holds at S1b's stores, and `rD_neg1` decides M2's value there is −1. DnSpecM2's examples (row 864) tie
  that spec value to the object's NATIVE outcome on all 616 census cases, T1 and T2 among them.
- LIMITS: B1 is assumed, as everywhere in musl's chain (T's ONE-REGION rule); the post is about T's term over VIRC, not the
  x86 code; `dnBoundM2` is a loose fuel (row 864). Route step 4 (`dn_versions_m2`: M2 equals v1.1.1 on check W's domain) is
  NOT here; the pin notes that W's domain must carry v1.1.1's copies against the CLAMPED room (min(space, 256)).

## Receipts
- Pin d9e11a2c: tools/mk_dn_m2_h.py ed678476caad13e0, GreenDnM2H.lean b4c9a921137fc2fd, GreenDnM2H2.lean 5197507eacea43ef,
  attempts/DnM2HRed.lean 1ae1ea38fdbfd6d2 (sha256/16); unchanged at this scoring.
- Gates over 713b610a..d9e11a2c: paths, infra, trailers, prose, claims, each rc 0; `--msg-file` and `--body-file` on the pin's
  message rc 0. open_census 0 findings. 0 home paths in both logs.
