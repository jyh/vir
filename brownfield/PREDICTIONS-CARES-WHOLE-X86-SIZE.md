# PREDICTIONS-CARES-WHOLE-X86-SIZE — STATUS-vir row 799: the whole's compiled size and its typed lift, by evaluation (pinned before its build)

Written 2026-12-06 by the 189th vir head on local branch `brownfield-layer`. **Pinned BEFORE the build.** The object is committed
with this file. PRICE-CARES-WHOLE-X86 §4 names this probe as the first act: it re-prices option M's witness row.

## The object
**`attempts/CaresWholeX86SizeProbe.lean`** (a probe, no theorem). It imports X86WitAd, X86Avj and CaresWholeWjProbe and:
- builds the whole's typed lift in TypedAvj's form: Γ₀ four caps; the fix's argument type by `inferA` under the five `ofInt`
  binds (w32, w32, w16, w32, w32); result `bits 32`; `eTyWh` at the 0a instance (1, 1, 4660, 1, 1280);
- prints, by `#eval` (compiled evaluation, NOT the kernel): (i) whether the argument type is `tunit`, the checker's verdict on
  the typed lift and on the `tunit` lift; (ii) the compiled byte count at ilen15/base0 for hardened adler (`eTyAj 1 2`, the
  CONTROL) and for the whole; (iii) both stub heads and both tables' lengths; (iv) both word programs' buffer needs.

## Predictions
| id | prediction |
|---|---|
| Z1 | bf-767, `PRIO=P2 ./logged-build.sh bf-767 attempts/CaresWholeX86SizeProbe.lean`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`. |
| Z2 | CONTROL: adler's byte count prints **973681**, the numeral in X86WitAdj.lean's `bytesAdj_eq` (read at this pin by `grep -oE '\) = [0-9]+ := by' Brownfield/S2B/X86WitAdj.lean`, which prints `) = 973681 := by`). |
| Z3 | The first `#eval` prints `(false, true, false)`: the argument type is not `tunit`; the checker ACCEPTS the typed lift (PRICE-CARES-WHOLE-X86 §1's reading: no new rule at stage 1, four caps and the selects included); it refuses the `tunit` lift. |
| Z4 | The whole's byte count is between **5.0×** and **12.0×** adler's. Basis: the census's TL ratio 5.73× and state-projection ratio 11.2× (logs/cares-whole-x86-census.out). |
| Z5 | 1 log, against a bound of 2. |

**Measured, not predicted:** the stub heads, the tables' lengths and the buffer needs (printed for the witness's price).

## What each outcome means for the price
- Z3 false: stage 1 needs work that §1's reading did not see. That is the price page's first "wrong" condition; the chain is
  re-priced before any stage pin.
- Z4 above 12×: the witness row of option M is re-priced upward and taken first. Below 5×: the projections cost less than
  their count.
- Limits: `#eval` is not the kernel. A `true` here does not show that `checkT_sound … (by rfl)` closes within its budget; it
  shows only that the checker's answer is `true`.
