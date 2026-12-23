# STATUS-vir row 572: crc32_z's L2 value carried onto S2B's typed instance through S1 — results against PREDICTIONS-S2B-TRANSFER (a9e5de3)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- the predictions a9e5de3;
- TransferCv.lean, committed before any build (88a4c5a);
- bf-210 RED, one error (1fcc0da, fixed);
- bf-211 GREEN.

**Every ⟶₂ run of the term S2B's chain compiles (`instL 0 [cap g, cap b] (eTy crc len)`) that returns, returns crc32_z's value,
with both regions intact** (`cv_value_typed`, on `[propext, Classical.choice, Quot.sound]`). The proof is 10 lines (TransferCv.lean:37–46) [CORRECTED, READ-572 L1: first typed "9 lines"]. It uses no new
⟶₂ lemma: `s1_refines` takes the run to an IR `done` of the typed term's `lowerT`. That is `eCv'`'s `lowerT` (`cv_lowerT_link`, by
`rfl`), and `s1_converse` takes it back to a ⟶₂ run of `eCv'`. Row 567's `CVV.crc32_cv_value` then gives the value.

## Scored
| id | measured | verdict |
|---|---|---|
| TR1 | `cv_lowerT_link`, `cv_frag_typed` and `cv_frag_eCv'` hold by `rfl`, on `[propext]`, in both builds. | **HOLDS** |
| TR2 | `cv_value_typed` is GREEN in bf-211 on the three axioms. Its proof cites `s1_refines`, `s1_converse` and `CVV.crc32_cv_value` and no new ⟶₂ lemma. bf-210's one error was a name: `crc32Val` lives in `Brownfield.CRS`, which the file did not open. | **HOLDS** |
| TR3 | 53 lines, against ≤ 70. 2 builds, against ≤ 3. | **HOLDS** |

## Where the S2B route on crc32_z stands
For S2B's instance of crc32_z, these now hold:
- the TYPE premises: `hty`, `hw`, `hf` (row 570);
- the STATIC premises: `hok` under `inRange crc` and `inRange len`, `hT`, `hg`, `hlen` (row 571);
- the VALUE of every returning ⟶₂ run (this row).

Combined with `compile_refines_noovf` (row 569's B copy), the S2-compiled word code's result is `VRel`-related to crc32_z's value.
That needs the four premises still open:
- `EnvRel` and `Layout`: the two caps' slots in the word environment;
- `MemRel`: the two regions in word memory;
- `SrcInRange`: every atom the run evaluates in range. This one is a real proof about the run, not an instantiation.

After those comes SURVEY §4 part (iii): S3, the step to x86.

## Limits
- Partial correctness: it covers runs that return. No-fault of the typed instance is not carried. `s1_refines` maps a fault to a
  stuck IR run, but no converse for that was written.
- The value is stated through `valOf`, the word the compiler relates. That is what `compile_refines_noovf`'s `VRel` consumes.
