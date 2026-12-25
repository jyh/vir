# PREDICTIONS — STATUS-vir row 744 step 5c: X86WitCr's table read-back split (memory by the kernel, store by a lemma)

Pinned 2026-12-05 by the 176th vir head on local branch `brownfield-layer`, BEFORE the edit below and before any build of it.
PREDICTIONS-HARDENED-GS-5 and -5b are not edited; RESULTS-HARDENED-GS-5b records bf-575 (stopped at 17 min 30 s, ~22 GB).

## The edit (X86WitCr.lean only)
- `wrTblCr b m k`: k cells from b, cell j written with `BitVec.ofInt 64 (table.getD j 0)` (the table's VALUE, not a store
  lookup); `memCr` writes the table through it (the src cells, the driver words and the four arguments as before).
- `repCr_T` becomes three declarations: `memTCr` (∀ i < 256, `cpuCr.mem.readN (cell i) 8 = BitVec.ofInt 64 (table.getD i 0)`,
  by `decide +kernel` with the heavy-decide options: no map in it), `storeTCr` (∀ i < 256, `scaleMem (σCr ⊎ Store.empty) (cell
  i) = BitVec.ofInt 64 (table.getD i 0)`, GENERIC: `cellT_toNat`, the index `(0x70000000 + 8 i) / 8 = 0x0E000000 + i` by omega,
  `uCr`, `HCr_lookup`, `if_neg` / `if_pos` by omega, `Option.getD_some`, `fgCr` at that index), and `repCr_T` by `trans`.
- Red 8 is regenerated from the edited object by tools/mk_ground5_red.py (same needle); its site goes in ADDENDUM 1.

## Predictions
| id | prediction |
|---|---|
| GX1 | `git diff 66015c8 -- Brownfield/S2B/X86WitCr.lean`: `wrTblCr` added, `memCr`'s table writer changed, `repCr_T` replaced by `memTCr`, `storeTCr` and the `trans`; nothing else. `tools/open_census.py` 0 findings; `tools/mk_ground5_red.py --check` EQUAL. |
| GX2 | **GREEN at the first build**, the file compiled in **under 10 minutes** (bf-574's whole failed file took 152 s): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; all nine `#print axioms` within the three; the main side's `#check` (its own block): one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`. This also measures 5b's cure: `HTCr_lookup` (:63 before) and `dZT` (:80) build. |
| GX3 | **Red 8**: `saltbuild EXIT=1`, exactly ONE error, at the `decide` of `driverCall_cr`'s `words` arm `| 1, _` (site in ADDENDUM 1). |
| GX4 | The censuses at the final commit: plain **32 GROUNDED, 0 UNGROUNDED, 0 OPEN**; against b5c1835 EXACTLY two whole lines change (`crc32_x86`, `crc32_x86_of_gen`); hardened identical. |
| GX5 | **≤ 3 logs** from bf-576. If the build runs past 10 minutes, I stop it by pid and record the wall here. |

## What would show this file wrong
any other line of X86WitCr changing; the build red, or past 10 minutes; the red aborting, firing elsewhere or more than once;
a census row moving beyond the two.

## ADDENDUM 1 — the edit and the red's site (2026-12-05 14:47 PST, at ae54850, before either build)
- GX1 measured: `git diff 66015c8 -- Brownfield/S2B/X86WitCr.lean` adds `wrTblCr`, changes `memCr`'s table writer, and replaces
  `repCr_T`'s proof by `memTCr`, `storeTCr` and the `trans`; nothing else. `tools/open_census.py` 0 findings (index 4,825);
  `tools/mk_ground5_red.py --check` EQUAL.
- **Red 8's site** (regenerated): attempts/X86WitCrMutL.lean **:374:74** (`driverCall_cr`'s `words` arm `| 1, _`).
