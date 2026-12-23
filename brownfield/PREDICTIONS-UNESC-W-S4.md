# PREDICTIONS-UNESC-W-S4 — STATUS-vir row 823 S4: THE VALUE of the W twin from its closed program, and a closed witness (pinned before its build)

Written 2026-12-06 by the 197th vir head on local branch `brownfield-layer`, after S3b (RESULTS-UNESC-W-S3B1 3/3,
RESULTS-UNESC-W-S3B2: `w0V`, block 0's value triple). **Pinned BEFORE any build of these objects.** **Every result names the
helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not
addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## Scope
S4 is PRICE-UNESC-W-0B's last stage: the claim against S1b's spec (`joinW`, `sizeW`, `TagsW`), from the CLOSED program.
- `eWv'` (the cap-var term with its four caps substituted, RefuteUnescW's `eW` order) and `eWv'_eq` (it is the dispatcher's
  fix atom applied to block 0's state, by `rfl`; the right-hand side is tools/splice_entry_cv.py's output, spliced). W's term is
  68,757 B against D6's 36,326 B, whose `eUj'_eq` builds by `rfl` (GreenUnescD6CvJ, 3.7 s in bf-580).
- `tagsAt_of`/`tagsAt_of_tagsW`: S1b's TagsW is S3b's TagsAt at av = 1.
- `joinW_len`: |joinW … ts| ≤ sizeW … ts (GreenUnescM2V2's `unesc_len` and `bsN_len`), so the size test never takes the NULL
  arm and the value post's case is `(true, 0)` with the heap `(joinW …).dropLast ++ [0]`.
- `unesc_w_cvj_value`: the claim, hypotheses TagsW, ts ≠ [], the byte premises, each z_j the string's least zero inside its
  region with z_j < 2^63, sizeW < 2^64, and **sizeW = Lc (heapcap's allocator contract: call is exactly the size asked)**.
- **The closed witness** (a seat card): w.native.txt's row
  `p2 5c,00 78,79,7a,00 0,1,2,0 -> STR 5c,20,78,79,7a,00` (s1 is the CVE's trailing backslash, run under the fix); `w_heap`:
  the spec's heap there IS the native output; `w_witness`: the claim at that instance with every hypothesis discharged by
  `decide` (through `cellsAt_bytes`/`cellsAt_noZr`, which reduce the ∀-over-Int premises to Nat-bounded ones), restated with
  the native bytes. **Its limit:** it shows the hypotheses are jointly satisfiable at a natively measured instance; it does not
  apply the triple to a concrete store (the four-region precondition's satisfiability is RefuteUnescW's `P4` at `wst4`).

## The objects
- `tools/mk_unesc_w_s4.py` (new): the hand-written proof text in two templates; the entry and the witness's bytes spliced
  (s1, s2, NewArgv's cells, z1, z2, ts, Lc = sizeW and the heap read from the row; refused unless the row is unique and STR, the
  tags 1 or 2, and the heap's length = Lc), each placeholder refused unless at its stated count.
- `Brownfield/GreenUnescWJV3.lean` (generated, 9,909 B) and `Brownfield/GreenUnescWJV3Red.lean` (generated, 2,703 B):
  `unesc_w_value_noNul` (the heap claimed as `joinW` itself, not NUL-ended) and `w_heap_bad` (native byte 1 changed by +1).
- `open_census.py --dry` over both: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US4-1 | Both generated files equal a fresh regeneration (`cmp` 0), at the pin and at scoring. |
| US4-2 | bf-901, `PRIO=P1 ./logged-build.sh bf-901 Brownfield.GreenUnescWJV3`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the 8 axiom lines within {propext, Classical.choice, Quot.sound}. |
| US4-3 | bf-902, `PRIO=P1 ./logged-build.sh bf-902 Brownfield.GreenUnescWJV3Red`: `saltbuild EXIT≠0`; exactly 2 errors in both orders, at line 40 (`unesc_w_value_noNul`'s `exact jWv H rfl rfl`) and line 43 (`w_heap_bad`'s `decide`). |
| US4-4 | 2 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files at scoring. |

## What would show it wrong
- `eWv'_eq` red or slow: the spliced right-hand side is not the closed instance's normal form, or the `rfl` does not scale to
  68 KB (then the fold goes the S12 way: the kernel and peels).
- the claim red at `hD`/`hle`: the size word's reading not reducing to sizeW under `simp` and `omega` at 0 ≤ sizeW < 2^64.
- `w_witness` red: a premise of the claim false at the native instance (then the claim is vacuous there), or a `decide` with no
  instance (a premise not in a decidable form).

## ADDENDUM 1 (the same head, after bf-901, before any further build): US4-2 FALSE as pinned; one named argument added
- **bf-901** (`Brownfield.GreenUnescWJV3`): `saltbuild EXIT=1`, exactly 1 error (A 0, B 1), at 105:91, `omega could not prove
  the goal`: the `(by omega)` for w0V's `|ts| + 2 ≤ La` premise inside `unesc_w_cvj_value`. `unesc_w_cvj_value` and
  `w_witness` read `sorryAx` (the witness through the claim); the other six lemmas are within the three, among them
  **`eWv'_eq` [propext] (the 68 KB fold by `rfl` held)** and **`w_heap` [propext] (the spec's heap at the native row IS the
  native output)**.
- **The cause, read from omega's counterexample, not guessed:** the goal's La is `↑?m.193`, a METAVARIABLE: `have H := w0V …`
  has no expected type, and w0V's implicit `La` occurs in no argument elaborated before that `by omega` (the call names
  NewArgv, call and fu, not La).
- **The change, in tools/mk_unesc_w_s4.py:** `(call := call) (fu := fu)` (stated 2: the claim and the red file's copy of it) →
  `(call := call) (La := La) (fu := fu)`. The regenerated files each differ from the pin's at exactly that one line (105 in the
  green, 34 in the red); no line moves, so the red's pinned sites (40, 43) stand.
- **Pinned now:** US4-2′: bf-902, `PRIO=P1 ./logged-build.sh bf-902 Brownfield.GreenUnescWJV3`: `saltbuild EXIT=0`, 0 errors in
  both orders, 0 `sorry`, the 8 axiom lines within the three. US4-3′: bf-903 is the red build (US4-3's statement, lines 40
  and 43). US4-1 is re-read at scoring against the addendum's generator. US4-4 FALSE as pinned: 3 logs, not 2.
