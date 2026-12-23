# RESULTS — STATUS-vir row 739 V1: the HARDENED c-ares versions composition at x86 (pinned f0f50af)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (f0f50af); the objects, committed
before any build (72410e6); bf-534 (green); ADDENDUM 1; bf-535 (the red).

**Row 709's version theorem for c-ares CVE-2016-5180 holds at x86 over the HARDENED programs with one premise more.**
`S2BX.cares_versions_x86j`: off the bug (L2's hypotheses, word for word) and with every cell of name's region a byte, the compiled
hardened 1.11.0 count returns cntK and the hardened 1.11.0 writer, in exactly that room, returns retC (enc s); the hardened 1.12.0
size returns z + 2 and the hardened 1.12.0 writer, in that room, returns the same retC (enc s); or each takes the resource exit.
The statement differs from row 722's `cares_versions_x86` in the four programs' names and the `hbyte` binder only.

| id | measured | verdict |
|---|---|---|
| HC1 | Item5X86Ej is 11,867 B and 137 lines, the size the dry run printed (ADDENDUM 1: the first 11,867 bytes of the `--print` extraction `cmp` 0; the extraction's last byte is `print`'s newline). A token diff against Item5X86Ev's statement (a scratch script, every differing run listed): each slot's `Γ… eTy…` pair (11 times each), its typed term and return type (`eTyK`/`kvTr` → `eTyKj`/`kjTr`, `eTyW`/`wvTr` → `eTyWj`/`wjTr`, `eTyZ`/`zvTr` → `eTyJ`/`zjTr`, `eTyE`/`fvTr` → `eTyFj`/`fjTr`), the theorem's name, and ONE insertion, the `hbyte` binder. Nothing else. | **HOLDS** |
| HC2 | bf-534, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `cares_versions_x86j` on [propext, Classical.choice, Quot.sound]; the file has 1 theorem, 3 `have`s and 1 `exact`. | **HOLDS** |
| HC3 | bf-535 (audit, the tool's `--mutant`): `saltbuild EXIT=1`, **ONE error, at :129:54, `omega could not prove the goal`**, as ADDENDUM 1 placed it; plain `grep -c error` reads 1 beside it. | **HOLDS** |
| HC4 | 2 logs (bf-534, bf-535), `ticket P2` on both, against the bound 3. `git diff --name-only --diff-filter=MDR f0f50af^..HEAD -- '*.lean' tools/` lists 0 (the `A` filter lists the 3 new files: the control). | **HOLDS** |

**4 of 4 HOLD.**

## Where row 739 stands
V1 DONE in 2 logs (PRICE-HARDENED-VERSIONS: 2–3). Next: V2, the closed witness at "a" (X86WitEv's template over the hardened
programs, `hbyteZ` once; the hardened writers' code facts are the new kernel work), then V3 (the main side; each writer's word stop
measured first) and V4 (the x86j census). Row 739: 2 of 6–13 logs spent.
