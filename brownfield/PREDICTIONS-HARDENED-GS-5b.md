# PREDICTIONS — STATUS-vir row 744 step 5b: X86WitCr's table map made irreducible to the elaborator

Pinned 2026-12-05 by the 176th vir head on local branch `brownfield-layer`, at 4fa8535, BEFORE the edit below and before any
build of it. PREDICTIONS-HARDENED-GS-5 is not edited; it is scored as it stands (its GV2 false: red at the first build).

## What happened (measured, not predicted)
**bf-574** (X86WitCr at 0de54f1): `saltbuild EXIT=1`, five errors (the `error: file:line:col` form), three causes:
1. **:63:2** (`HTCr_lookup`'s `show (insTCr … 256).lookup a = _`) and **:80:75** (`dZT`, the `h2` of `(memTCr_iff a).1 h2`; plus
   the linter failure it caused at :79:0): `maximum recursion depth has been reached`. Each is an elaborator defeq check with a
   projection (`σTCr.H`) on one side, where lazy delta unfolds `insTCr … 256` one insert at a time. X86WitEv's identical code
   is cheap because its map is `Store.fill` of 3 cells; here it is 256 deep.
2. **:310:0** (`repCr_T`, the 256 table cells' read-back by `decide +kernel`): `(deterministic) timeout at whnf`, 200,000
   heartbeats (the default: unlike the file's other heavy decisions, it carried no `set_option`).
3. **:314:8**: `(kernel) unknown constant repCr_T`, a consequence of 2.
`lookup_insTCr`, `tblInR`, `cellT_toNat`, `bytesCr_eq` and `okCr` passed (their axiom lines print; `lookup_insTCr` and `okCr`
on the three, `bytesCr_eq` on [propext]); the main side's `#check` printed one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`,
0 `ResWhy` (over sorried premises, so no verdict).

## The edit (X86WitCr.lean only)
- `HTCr : Finmap … := insTCr tl_crc32_cv_crc_table_init gTCr 256`, marked **`@[irreducible]`**, and `σTCr := ⟨HTCr, …⟩`: the
  elaborator never unfolds the 256 inserts; the kernel (every `decide +kernel` fact) still does.
- `HTCr_lookup` by `show HTCr.lookup a = _`, `rw [HTCr, lookup_insTCr]`, then `by_cases` on the condition with
  `simp only [if_pos …, if_pos …, fgCr]` / `simp only [if_neg …, if_neg …]` — no `rfl` and no `simp` over the map.
- `repCr_T` gets `set_option maxRecDepth 200000` and `set_option maxHeartbeats 4000000`, as every heavy decision in these
  witness files carries.
- Red 8 (attempts/X86WitCrMutL.lean, never built) is REGENERATED from the edited object by tools/mk_ground5_red.py (same
  needle, the table length word 256 → 255); its site moves with the edit and goes in ADDENDUM 1.

## Predictions
| id | prediction |
|---|---|
| GW1 | `git diff 4fa8535 -- Brownfield/S2B/X86WitCr.lean`: only `HTCr` (added), `σTCr`'s H, `HTCr_lookup`'s proof and `repCr_T`'s two option lines change. `tools/open_census.py` over the object: 0 findings. `tools/mk_ground5_red.py --check` EQUAL. |
| GW2 | **GREEN at the first build** of the edited object: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all nine `#print axioms` within [propext, Classical.choice, Quot.sound]; the main side's `#check` (its own block): one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. |
| GW3 | **Red 8**: `saltbuild EXIT=1`, exactly ONE error, at the `decide` of `driverCall_cr`'s `words` arm `| 1, _` (site in ADDENDUM 1). |
| GW4 | The censuses at the final commit: plain **32 GROUNDED, 0 UNGROUNDED, 0 OPEN**; against b5c1835 EXACTLY two whole lines change (`crc32_x86`, `crc32_x86_of_gen`, UNGROUNDED → GROUNDED); hardened identical. |
| GW5 | Budget **≤ 3 logs** from bf-575. |

## What would show this file wrong
any line of X86WitCr other than the four named changing; the edited object red again; the red aborting, firing elsewhere or
more than once; a census row moving beyond the two.

## ADDENDUM 1 — the edit and the red's site (2026-12-05 14:27 PST, at 66015c8, before either build)
- GW1 measured: `git diff 4fa8535 -- Brownfield/S2B/X86WitCr.lean` adds `HTCr` (with its docstring) and changes `σTCr`'s H,
  `HTCr_lookup`'s proof and `repCr_T`'s two option lines; nothing else. `tools/open_census.py` over the object: 0 findings
  (index 4,822). `tools/mk_ground5_red.py --check` EQUAL.
- **Red 8's site** (regenerated): attempts/X86WitCrMutL.lean **:345:74** (`driverCall_cr`'s `words` arm `| 1, _`).
