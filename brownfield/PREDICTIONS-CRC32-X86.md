# STATUS-vir row 562: the x86 edge for zlib crc32_z — a PRICE; predictions pinned before the probe and before reading x86lean

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`, after row 561 (RESULTS-CRC32-MC b6a7989).
**When this file is committed:** nothing for this row has been probed or built. The only things read are the brownfield brief
(Addendum 7, the S2/S3 price for T's terms in general), RESULTS-KM3-T (row 515's premise census), and the text of
compiler/VIRC/Fragment2.lean (`Tm.ok2`, `Fragment2.ok`). x86lean's CRC-32 work has NOT been read.

## The object and the question
The terms: CRO's `eCrc` (TL_crc32.lean, the original crc32_z, `--layer --no-default`, read-only global; its term = V1's) and CM's `eCrcM`
(TL_crc32_mcj.lean, the probed term). Both are proved at L2: safe (rows 555, 557, 561) and computing CRC-32 (rows 556, 557, 561).
The question is what it costs to carry either of them to x86-64 through VIR's stage theorems (`compile_x86`, s3/S3/Cross3.lean:41),
and what x86lean's public CRC-32 work offers to compare against. This row writes a price. It proves nothing.

## Predictions
| id | prediction |
|---|---|
| PX1 | **The premises at one tuple.** At (crc, b, len, g) = (0, 0, 1, 1), for both terms: `Fragment.ok` holds (as `frag_crc` and `frag_mcj` already show for every argument); `Tm.ok2` holds (layer mode emits no alloc and no free, and every int constant is in range), so `Fragment2.ok` holds. All three are decided in one probe module, in ≤ 2 builds. |
| PX2 | **⊢₂ is the ONLY failing source-side premise, for a reason other than row 515's.** These terms carry no constant-headed app (`--no-default`), so KM3's argument does not apply. The wall is that the dispatcher's `fix` takes a state tuple holding buf's cap and the table's cap, and ⊢₂'s fix and λ rules require a cap-free type (l2/VIRL2/Typing2.lean). This is established by reading the rule and the term's tuple. It is NOT proved for every lift. |
| PX3 | **The price is Addendum 7's item 1 alone.** S2-B typing (a simple typing that admits caps in atoms, tuples and fix types) costs 10–30 builds, plus 5–15 for the lift's annotations. Items 2 and 3 (alloc/free and the bump op) are not needed, because PX1's `Tm.ok2` holds. **15–45 builds**, against Addendum 7's 50–135 for the general case. |
| PX4 | **x86lean's CRC-32 is not a ∀-input theorem about zlib's crc32_z.** x86lean names CRC-32 in scalar x86 as its PoC target (the fleet map). Predicted: at its current default branch, what exists is (a) absent, or (b) a routine run on concrete inputs against a reference, not a theorem for every input, and in either case not clang's code for zlib's crc32_z. So the first comparison is of VALUES (the same CRC on the same bytes), not of instruction bytes. Read at a named sha. |
| PX5 | **The cheapest first act** is PX1's probe (≤ 2 builds, `decide` at one tuple). The S2-B typing is a design row of its own, with its own predictions, and is not started here. |

**What would show this file wrong:** a premise in PX1 that does not hold; a ⊢₂ wall located anywhere other than caps in the fix's
type; an x86lean ∀-input CRC-32 theorem; a price outside 15–45 builds on Addendum 7's own rates; a row edited after the probe ran.
