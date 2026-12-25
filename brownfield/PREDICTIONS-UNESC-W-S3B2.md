# PREDICTIONS-UNESC-W-S3B2 — STATUS-vir row 823 S3b-2: the W twin's ENTRY (the sizing walk and the set-up), by hand (pinned before its build)

Written 2026-12-06 by the 197th vir head on local branch `brownfield-layer`, after S3b-1 (RESULTS-UNESC-W-S3B1, 3/3: the outer
copy loop). **Pinned BEFORE any build of these objects.** **Every result names the helm's condition (@130,049,419): under
`--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program
is not byte-for-byte sudo's caller.**

## Scope
W's 11 blocks with no D6 counterpart (PRICE-UNESC-W-0B §1), read from T's term before writing (block_map's walk under W0A's
flags, a scratch script, not of record): b0 sets every scalar slot (size 0, d7 0, av 1, to/from/retval 0, the flag clear, from's
tag 0) after NewArgv's probe at 0; b1 loads NewArgv[av] and tests it; b2 sets d7 := 0; b3 loads the tag AGAIN, converts d7 by
`toIntS 64`, reads `0 + d7` THROUGH THE DISPATCH (tag 1 s1, tag 2 s2), its poison join, then the byte test; b4 `d7++`; b5
`size += d7 + 1`; b6 `av++` with av's probe; b7 `size == 0`; b8 heapcap's `ite false` (the allocator's contract); b9 NULL; b10
`to := 0`, `av := 1`, the probe at 0. No existing proof walks a sizing loop (D6's and the earlier sudo proofs take size as a
parameter), so nothing here is a port; the strlen loop follows GreenCaresSizeCvV's `z1` (d7 = ofInt 64 c, toIntS by an explicit
`mopR` with `toIntS64`, c < 2^63). The closed-term fold (`eWv'_eq`) and the claim are S4; this stage ends at block 0's triple
for ANY incoming state (block 0 overwrites every scalar slot).

## The objects
- `Brownfield/GreenUnescWJV2c.lean` (new, by hand): `ofInt64_ne0`, `sizeW_nonneg`, `sizeW_pos`; `w3V1`/`w3V2` (the strlen loop on
  s1/s2, by strong induction on z − c, to block 5 at d7 = ofInt 64 z); `w1V` (the sizing walk at block 1 by induction on the
  tags, size = ofInt 64 acc, to block 7 at ofInt 64 (acc + sizeW … ts)); `w7V` (blocks 7, 8, 10 to block 11; the size test
  closed whether the stepper decides it from `ofInt 64 N ≠ 0` or leaves a value branch, by `first`); `w0V` (block 0, the walk
  from av = 1, w7V, and S3b-1's w11V at t = 0, P = []: the value post with S = joinW … ts, D = (ofInt 64 (sizeW … ts)).toNat).
  Hypotheses of w0V: TagsAt at 1, |ts| + 2 ≤ La, ts ≠ [], the byte premises, each string's least zero z_j (0 ≤ z_j < L_j,
  z_j < 2^63, NoZr), sizeW < 2^64, and the size word's reading ≤ Lc.
- `Brownfield/GreenUnescWJV2cRed.lean` (new): `w1_nil_plus1` (the walk's end claimed at size acc + 1) and `w3V1_tag2` (the cell
  holds 2 while the strlen loop's facts are s1's).
- `open_census.py` over both: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US3B2-1 | bf-898, `PRIO=P1 ./logged-build.sh bf-898 Brownfield.GreenUnescWJV2c`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 7 axiom lines within {propext, Classical.choice, Quot.sound}. |
| US3B2-2 | bf-899, `PRIO=P1 ./logged-build.sh bf-899 Brownfield.GreenUnescWJV2cRed`: `saltbuild EXIT≠0`; exactly 2 errors in both orders, one at line 27 (`w1_nil_plus1`'s `exact jWv (H7 _ _) rfl rfl`) and one at line 51 (`w3V1_tag2`'s `refine ite_cases`, the stepper having stopped at the s2 read). |
| US3B2-3 | 2 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- w3V red at the manual steps: block 3's first two operations are not a `let` of the NewArgv cap and its load (the walk above),
  or the explicit `toIntS` step's operand is not d7's `ofInt 64 c`.
- w3V red after the read: the poison join or the byte test meet a form the context facts (`f (s + c)` and `f (s + (0 + c))`)
  do not cover.
- w1V red at block 5: `size + (d7 + 1)` not equal to `ofInt 64 (acc + (z + 1))` by `ofInt_add` and the literal 1.
- w7V red: neither the decided nor the value-branch arm closes the size test (then the test's form is other than `decide`).
- w0V red at the bridges: w11V's TVwg conclusion not meeting TWv after `put_nil`, or `0 + 1` (b0's and b10's av) not
  reducing to 1 in the jump's `rfl`.

## ADDENDUM 1 (the same head, after bf-898, before any further build): US3B2-1 FALSE as pinned; one lemma added
- **bf-898** (`Brownfield.GreenUnescWJV2c`): `saltbuild EXIT=1`, exactly 3 errors (A 0, B 3), each `failed to synthesize
  Decidable (0#Width.w64.n = BitVec.ofInt 64 0)`: at 178:32 and 191:32 (w1V's call of w3V1/w3V2, the premise d7 = ofInt 64 0
  after block 2's `d7 := 0`) and 248:44 (w0V's call of w1V, the premise size = ofInt 64 0 after block 0). `w1V` and `w0V` read
  `sorryAx`; the other five declarations are within {propext, Classical.choice, Quot.sound} (`sizeW_pos` within
  {propext, Quot.sound}). Nothing else red: the manual steps, the explicit `toIntS`, the poison join, the strlen loop, the
  sizing sum and all four bridges held.
- **The cause, read from the error, not guessed:** the premise's left side is the STEPPED zero, typed `BitVec Width.w64.n`, and
  instance search does not reduce `Width.w64.n` to 64, so `decide` has no `Decidable` instance (a seat card:
  discharge such an equation by `exact` of a lemma stated at `BitVec 64`).
- **The change:** one lemma `ofNat0_ofInt0 : BitVec.ofNat 64 0 = BitVec.ofInt 64 0 := by decide` (at `BitVec 64`, after
  `sizeW_pos`), passed in place of `(by decide)` at the three sites (exactly 3 in the file; the red file has none). The red
  file is byte-identical.
- **Also read in bf-898 (not a prediction):** w7V's `first` closed on its FIRST arm: the stepper decided `size == 0` from
  `hN0` in context (the linter reports the second arm never executed).
- **Pinned now:** US3B2-1′: bf-899, `PRIO=P1 ./logged-build.sh bf-899 Brownfield.GreenUnescWJV2c`: `saltbuild EXIT=0`, 0 errors
  in both orders, 0 `sorry`; the 8 axiom lines (7 + `ofNat0_ofInt0`) within the three. US3B2-2′: bf-900 is the red build
  (US3B2-2's statement, lines 27 and 51). US3B2-3 FALSE as pinned: 3 logs, not 2.
