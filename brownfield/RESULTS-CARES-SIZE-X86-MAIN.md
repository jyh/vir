# RESULTS — STATUS-vir row 728: X86WitZv on the MAIN side (PREDICTIONS-CARES-SIZE-X86-MAIN, pinned 3a7af0e)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the price and the pin (3a7af0e, 2026-12-05 10:17:43);
WRunDet and X86MainZv's measurement form committed before any build (7558607, 10:23:01); bf-462 (the measurement); the final
form and its red generated from one draft, ADDENDUM 1 fixing K and the red's site, committed before either was built (b422b9d,
10:26:00); bf-464; bf-465.

**At the name "a", c-ares 1.12.0's compiled size function returns 3 as a word: the MAIN side of `cares_size_x86_value`.**
`S2BX.cares_size_x86_mainZ` has no hypothesis: the x86 run is R3-related to a word run that ends `done`, with words VRel-related
to z + 2 = 3. Row 725's witness gave only the disjunction (DONE, or the resource exit); this refutes the resource side at the
input, without running the x86 machine: the word machine is a function (`wn_eq_runWS`), the run at "a" stops at step 33, and no
state on the way has a reason to return RES at `layZ` (`noResZ`, a kernel `decide` over all 34 states).

| id | measured | verdict |
|---|---|---|
| MZ1 | bf-462: WRunDet GREEN at its first build; `wn_eq_runWS`, `runWS_stop`, `noRes_of_runWS` each on [propext, Quot.sound]. The `DecidablePred (S3.ResWhy L)` instance (by `inferInstanceAs` and `isFalse id`) reduced in the kernel; no Bool fallback was needed. | **HOLDS** |
| MZ2 | bf-462's `#eval`: `(some 33, "done [3]", 18, 2)`: K = 33 (≤ 200), the end state `.done [3]`, at most 18 ENV words and 2 frames on the way (layZ: 8,190 words, about 4,095 frames). bf-464: `stopZb` and `noResZ` GREEN by `decide +kernel`; the file built in 4.5 s. | **HOLDS** |
| MZ3 | bf-464: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `#check @cares_size_x86_mainZ` prints `∃ mm ws m', S3.R3 CZ PZ layZ (.done ws, m') (X86.runP PZ mm cpuZ) ∧ VIRC.B.VRel … (bits w64 (BitVec.ofInt 64 (1 + 2))) ws`, no hypothesis; `stopZ`, `noResZ`, `cares_size_x86_mainZ` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| MZ4 | bf-465 (audit, KZ := 32): `saltbuild EXIT=1`, **ONE error, at :24:70**: `decide` proved `(stepW tblZ (runWS tblZ KZ s0Z)).isNone = true` false. Plain `grep -c error` reads 1. | **HOLDS** |
| MZ5 | 3 logs (bf-462, 464, 465) against the price's 3–6; P2, every O95 row held. Row 728 added files only (WRunDet, X86MainZv, the red, the price, the predictions). **As written, the pinned check `git diff --name-only --diff-filter=MDR 3a7af0e..HEAD -- '*.lean' tools/` lists 3 files**, every one row 727's bf-460 fix (fbb5db6: X86WitEv.lean, its red, its template), landed on the same branch after this pin. | **HOLDS for this row; the check as written is a pin defect** (branch-wide, where the claim is row-wide) |

**5 of 5 HOLD** (MZ5 with the scope defect named).

## What it says, and what it does not
- One input ("a"), one layout (`layZ`), one store. The general fact (the RES side never fires for cares_size_fixed for every name
  under some room bound) needs a frame bound for table calls, which `S3.resWhy_false` (empty tables only) does not give.
- The method costs no x86 evaluation: the right disjunct names a WORD state, so refuting it needs only the word run, which the
  kernel evaluates in seconds here. It applies to any closed witness of a G-shaped theorem; row 729 takes the four conjuncts of
  `cares_versions_x86_closedV`.
- The GROUND census is unchanged by this row (it reads applications, not sides); `cares_size_x86_value` was already GROUNDED.
- `WRunDet.lean` is generic and names no program; its instance is the only `Decidable` for `S3.ResWhy` that `git grep -E 'Decidable.*ResWhy|ResWhy.*Decidable'`
  finds in either tree (brownfield-layer and row671).
