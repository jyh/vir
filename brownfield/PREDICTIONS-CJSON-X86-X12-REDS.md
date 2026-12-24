# PREDICTIONS-CJSON-X86-X12-REDS: cJSON_Minify's two x86 theorems with three changed statements and twice as they are (row 1053)

2026-12-24, the 375th vir head, local branch `row1053`. **Written and committed before build 8 of at most 28 (bf-1566).** The file is `attempts/CjsonX12Reds.lean` (245 lines, sha256 begins `15cbc12c41acfdb9`), written by `tools/mk_cjson_x12_reds.py` from the two module files and built alone; it has not been elaborated.

Five copies, each in its own namespace inside `Brownfield.S2BX`, each with the proof text of its theorem:
- **A** (`out_A`, line 19): S2B/X86OutCj's `cjson_minify_x86_out`; the cell clause says that json's cells hold the OLD contents, `(s ++ [0]).getD i 0` in place of `(CJM.region s out).getD i 0`.
- **B** (`value_B`, line 68): S2B/X86Cj's `cjson_minify_x86_value`; the done branch says that the returned words are related to 1, not to the declared 0.
- **C** (`out_C`, line 107): `cjson_minify_x86_out`; the cell clause is for `i < s.length + 2`, one cell behind json's region.
- **D** (`out_D`, line 156): `cjson_minify_x86_out` as it is. A control.
- **E** (`value_E`, line 205): `cjson_minify_x86_value` as it is. A control.

| id | prediction |
|---|---|
| R1 | bf-1566: `saltbuild EXIT=1` |
| R2 | exactly 3 error lines, all in this file, one each at line 60 (A), line 100 (B) and line 145 (C). None at line 156 or behind it (D and E) |
| R3 | each of the three is a mismatch of types. Line 60 is A's last `exact`, `S3.B.G.readback_cell … hHq`: `hHq` speaks of `CJM.region s out`, the statement asks for `s ++ [0]`. Line 100 is B's `exact ⟨mm, h⟩`: `h` has the value 0. Line 145 is C's `obtain … := regionAt_cell (σf := σf) hQ hi`: `hi` is `i < s.length + 2`, and the region of `hQ` has `s.length + 1` cells |
| R4 | the columns: 100:13 (`h`) and 145:53 (`hi`), each an `Application type mismatch`. For line 60 I name two and do not choose: 60:55 (`hHq`, an `Application type mismatch`) if Lean fixes the cell's number from the statement first, 60:10 (the whole term) if it does not |
| R5 | `out_D` and `value_E` each print `[propext, Classical.choice, Quot.sound]`. `out_A`, `value_B` and `out_C` each print a line with `sorryAx` |
| R6 | 0 `Built` lines: the file imports S2B/X86OutCj alone, which bf-1565 built |

**Where I am least sure.** B's two types are large and differ in one numeral deep inside (under `VRel`): before Lean reports the mismatch it may unfold definitions on both sides, and a limit may stop it first. Then line 100 would carry another message, or a second one, and R2 or R3 would fail there. A swapped-in statement has added such a timeout to a red before (bf-680). C's site rests on Lean reading `hQ` before `hi`.

## What the reds would and would not show
- A, B and C change the STATEMENT; the term and the proof text are the theorem's. A red shows that this proof text does not prove the changed statement. It does not show that the changed statement is false, and it does not show that a different program fails the theorem.
- A's clause is true of a text that the SPEC leaves as it is (`region s s` is `s ++ [0]`). The red is of the proof for every s, not of each instance.
- C's clause speaks of the cell behind json's region, where `(region s out).getD i 0` is 0 by the default: whether that cell's word is 0 at the done state depends on what lies behind the region, and nothing here says. The red shows only that `regionAt_cell` is not given a cell outside the region.
- D and E are the controls of the copying: the same text in a new namespace under a new name, green. They are not a second proof of anything.
- The theorems' premises are still met by no closed store that is shown: a red or a green of a statement over premises that nothing meets says nothing of a run. That is the witness's stage.

## Wrong if
A copy differs from its theorem in more than the name and the one line named for it (the generator refuses unless A, B and C differ in exactly 2 lines and D and E in exactly 1; it was run with three changed needles: two refused, and one, a needle that the theorem holds once, did not, as it should not); the file that bf-1566 builds has another sha256 than the one above (the log's header prints it); the predictions' commit is not an ancestor of the commit that holds bf-1566's log.
