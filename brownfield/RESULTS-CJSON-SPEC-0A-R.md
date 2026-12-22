# RESULTS-CJSON-SPEC-0A-R: cJSON_Minify v1.7.10, its value as a function, and its two CVEs refuted in Lean (row 919)

Scored 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`. Three pages of predictions: PREDICTIONS-CJSON-SPEC (e998e690; Addendum 1 at a28a7a14), PREDICTIONS-CJSON-0A-R (d4c3c6b1),
PREDICTIONS-CJSON-INV (a53e1c5f; Addendum 1 at 5801197c). Five builds, bf-1368 to bf-1372; the price said 6 to 8.
**DECLARED** (row 910): T reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.

**In one line:** what the C leaves in its buffer is a Lean function that the kernel can run; from the buffers of `"\` and of `/*` no postcondition at all is provable for the term, because its run sticks behind the
buffer; two closed strings end with the SPEC's cells; and nothing is proved yet about any other string *[row 1049: every closed string, RESULTS-CJSON-S4.md]*.

## What there is
- **`Brownfield.CJM.minify`** (CjsonSpec.lean): the kept bytes, or `none` where a string or a block comment is not closed; `buffer` is the whole buffer after the call. It was written from a Python mirror that is the C
  (clang -O0, ASan) on 13,124 of 13,124 inputs: all 11,111 strings of at most 4 bytes over 10 bytes, and 2,013 longer ones made for this row. 16 of those inputs are examples in the Lean file.
- **`mini_length`, `region_length`:** no more is kept than is read, from any place and in any mode; the buffer keeps its length.
- **`refuted_D1`, `refuted_D2`** (RefuteCjson.lean): for every postcondition Q there is no triple for T's hardened term from the buffer of `"\` (CVE-2019-11834) or of `/*` (CVE-2019-11835).
- **`v_D3`, `v_D4`:** from `{"a" : 1}` and from `/*/` the term's run in Lean finishes, and the cells are `buffer` of the string.

## Scores
| id | verdict | measured |
|---|---|---|
| CS1 | **HOLDS** | 11,111 of 11,111: 7,671 buffers equal, 3,440 `None` where the C reads behind its buffer |
| CS2 | **HOLDS** | 2,013 of 2,013: 1,646 and 367; no write behind the buffer, no hang |
| CS3 | **HOLDS** | six wrong mirrors, each red on both tables and on no input outside its own; M4 on 3,189 and 184, M5 on 251 and 183, all of those with that read |
| CS4 | **HOLDS** | bf-1368 `saltbuild EXIT=0` at the first build; both theorems on propext and Quot.sound |
| CS5 | **HOLDS** | bf-1369 `saltbuild EXIT=1`, one error, 87:111 |
| CS6 | **HOLDS** | both files byte-equal again; 2 builds |
| CJ1 | **HOLDS** | bf-1370 `saltbuild EXIT=0`; the three tests and the control, each on propext |
| CJ2 | **HOLDS** | bf-1371 `saltbuild EXIT=0`; 11 names, each on the three standard axioms at most, `json_of` and `spec_none` on none |
| CJ3 | **HOLDS** | stuck at (cap 0, cell 3) from both, T's cell; at `/*` the C reads one cell further, as pinned |
| CJ4 | **HOLDS** | both controls finish with the SPEC's cells |
| CJ5 | **HOLDS** | bf-1372 `saltbuild EXIT=1`, 6 errors, at the six pinned places, 6 times "is false" |
| CJ6 | **HOLDS** | both generated files byte-equal again; 5 builds in all |
| IV1 | **FALSE** | I1 fails at 3,373 arrivals and I4 at 1,013: my statements were wrong, not the term |
| IV2 | **HOLDS** | 9,317 done, 3,807 stuck, exactly where `minify` is `none` |
| IV3 | **FALSE** | the version W3 was written as wrong and is true |
| IV4 | **HOLDS** | J1 to J4, the corrected statements, at all 89,713 arrivals (59,783 · 7,011 · 6,992 · 15,927 at b3, b15, b23, b32) |
| IV5 | **HOLDS** | the five wrong versions fail at 4,392 · 36,201 · 26,322 · 3,564 · 3,373 arrivals |

## The invariant, as it stands for a proof
With s the string, closed; w the write index and j the read index; at each loop header, in the header's mode m:
0 ≤ w ≤ j ≤ |s|, the cells from w on are the old ones, and `minify s` is the first w cells followed by `mini (s from j on) m`. The writer works in place, and all that this asks of a proof is the middle clause: a store at w leaves the
cells from w + 1 on alone, and every read is at j or j + 1, where the cells are the old ones. The first version of the statements was false in three places, and running them found it in 18 seconds.

## What it is not
- **Not a theorem about the strings that are closed.** That the term gives `buffer s` for every closed s is stages S1 to S4; here it is two strings in Lean and 13,124 in T's own interpreter.
- **Not "refuted wherever the text is not closed":** two strings. That each of the 3,807 others gets stuck is T's interpreter's word *[row 1052: every text that is not closed faults, RESULTS-CJSON-DOMAIN.md]*.
- `none` is the C's fault for a buffer of exactly |s| + 1 bytes. In a longer one the C goes on into what lies behind the string.
- T's term, not the C: no theorem covers T. The C is Apple clang's -O0 build on an Apple-silicon Mac, with ASan.
- The invariants are tested, not proved, on strings of at most 40 bytes.
- Read by a non-author the same day (row 1047, the 316th head): the SPEC is the C rule for rule, by reading; the longer native table, the four generated files and the invariants' figures came out equal again; one sentence above corrected (the
  first paragraph forgot the two controls).

**Run it again** (from brownfield/): `python3 -I -B tools/cjson_spec.py check` (under a second), `python3 -I -B tools/cjson_invariants.py` (18 s), `./logged-build.sh NAME Brownfield.RefuteCjson`.
The longer native table is made by `tools/cjson_spec.py native BUILD_DIR OUT` (12 s, macOS).
