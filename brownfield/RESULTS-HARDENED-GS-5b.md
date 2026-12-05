# RESULTS — STATUS-vir row 744 step 5b: the irreducible table map (pinned ad11492) — its build STOPPED, re-pinned as 5c

Scored by the 176th vir head on local branch `brownfield-layer`, as the pin stands. The order: the pin (ad11492); the edit and
the regenerated red, committed before any build (66015c8); ADDENDUM 1 (a8c30f1); bf-575, stopped.

| id | measured | verdict |
|---|---|---|
| GW1 | `git diff 4fa8535 -- Brownfield/S2B/X86WitCr.lean`: `HTCr` added, `σTCr`'s H, `HTCr_lookup`'s proof and `repCr_T`'s two option lines changed, nothing else; `tools/open_census.py` 0 findings (index 4,822); `tools/mk_ground5_red.py --check` EQUAL. | **HOLDS** |
| GW2 | bf-575 compiled X86WitCr for **17 min 30 s** at ~100 % CPU with **~22 GB resident** (sampled twice; the box's free pages were 9,498 × 16 KiB), while a salt build (`Salt.MR.DoorFailsWitnesses`) waited 3 min behind it for the fleet's one heavy-job lock. I stopped my own Lean process by pid at 14:44; Lean exited 143, `saltbuild EXIT=1`. Lean prints a file's messages when the file finishes, so the log carries none from X86WitCr: whether the irreducible map cured :63 and :80 is UNMEASURED here. | **NOT REACHED** |
| GW3, GW4 | Not built / not measured at this object. | **carried to 5c** |
| GW5 | 1 log (bf-575). | — |

## The diagnosis (read from the object, not measured inside the run)
`repCr_T` decides 256 read-backs whose right side is `scaleMem (σCr ⊎ Store.empty)` at each table cell, and the memory's own
writes carry `scaleMem σCr` values: the kernel evaluates a lookup through the 258-entry insert-built map (and its unions) for
every cell. X86WitSf's 16-cell twin of the same fact was cheap because its map is a 16-cell `Store.fill`. Step 5c writes the
table's VALUES directly into memory and proves the store side by `HCr_lookup` generically, so the kernel never evaluates the map
for a table cell.
