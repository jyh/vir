# RESULTS-UNESC-W-S3B2 — STATUS-vir row 823 S3b-2: the W twin's ENTRY (scored against PREDICTIONS-UNESC-W-S3B2 and its ADDENDUM 1)

Scored 2026-12-06 by the 197th vir head on local branch `brownfield-layer`; the pin is 812dba74, ADDENDUM 1 is 26621847 (before
bf-899). **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL,
j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## Scores
| id | verdict | the reading |
|---|---|---|
| US3B2-1 | **FALSE as pinned** | bf-898: `saltbuild EXIT=1`, 3 errors (A 0, B 3), each `failed to synthesize Decidable (0#Width.w64.n = BitVec.ofInt 64 0)` at 178:32, 191:32, 248:44 (ADDENDUM 1). |
| US3B2-1′ | **HOLDS** | bf-899 (after ADDENDUM 1's one lemma): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 8 axiom lines, each within the three (`ofNat0_ofInt0` [propext]; `sizeW_pos` [propext, Quot.sound]; the other six [propext, Classical.choice, Quot.sound]). Built in 2.7 s. |
| US3B2-2 / -2′ | **HOLDS** | bf-900 (`GreenUnescWJV2cRed`, byte-identical to the pin): `saltbuild EXIT=1`, exactly 2 errors (A 0, B 2), at 27:25 (`w1_nil_plus1`'s `exact jWv (H7 _ _) rfl rfl`) and 51:25 (`w3V1_tag2`'s `refine ite_cases`), each `Application type mismatch`. |
| US3B2-3 | **FALSE as pinned** (the log count) | 3 logs (bf-898, bf-899, bf-900), not 2, as ADDENDUM 1 said. The file clause holds as written: `git diff --name-only --diff-filter=MDR 812dba74^..HEAD` lists 0 files (every file this stage touched is new since the pin's parent). Measured from the pin itself (`812dba74..HEAD`, `--diff-filter=M`): 2 files, `GreenUnescWJV2c.lean` and `PREDICTIONS-UNESC-W-S3B2.md`, both ADDENDUM 1's commit 26621847 and named there. |

## What is now proved (Lean, over T's unmodified hardened W term)
- **w0V**: from block 0 at ANY incoming state, with NewArgv holding the tags ts from cell 1 (`TagsAt` at 1, |ts| + 2 ≤ La,
  ts ≠ []), each string's least zero z_j (0 ≤ z_j < L_j, z_j < 2^63, no zero before it), byte premises, sizeW < 2^64 and the size
  word's reading ≤ Lc: the run meets the value post with S = joinW … ts and D = (ofInt 64 (sizeW … ts)).toNat. The heap region
  `call` holds fu on entry (the allocator's contract: T's `ite false` at block 8 is heapcap's trusted malloc).
- **The sizing walk is proved, not assumed:** `w1V` computes size = ofInt 64 (Σ (z_j + 1)) through T's tag dispatch on every
  tag, and `w3V1`/`w3V2` the strlen loop on s1/s2 at T's signed reading of d7 (`toIntS 64`).
- **The size test at block 7** was decided by the stepper from `ofInt 64 N ≠ 0` in context; w7V's value-branch arm was never
  executed (bf-898 and bf-899's linter lines).

## Not covered here (S4)
The closed-term fold (`eWv'`, the spliced entry), the bridge from S1b's `TagsW` to `TagsAt`, |joinW| ≤ sizeW (so the result is
`(true, 0)` and the heap `(joinW …).dropLast ++ [0]`), and a closed witness instance of the claim.

## Disclosed
- The line-51 red's error text (`ite_cases`'s `rfl` cannot unify: the goal is not an `ite`) does not print the stuck term; that
  the stepper stopped at the s2 read is inferred from the mutant's construction, not read from the log.
- bf-898 and bf-900's logs each carried one home path in the LEAN_PATH trace; rewritten to the committed form before the add.
- Every build this stage was registered BEFORE it started (a runner that writes its own registry row, then ends it from the
  log's EXIT line).
