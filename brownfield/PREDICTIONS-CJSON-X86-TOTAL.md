# PREDICTIONS-CJSON-X86-TOTAL: cJSON_Minify's two x86 theorems with the run discharged, and with room, without the resource exit (row 1053)

2026-12-24, the 375th vir head, local branch `row1053`. **Written and committed before build 10 of at most 28 (bf-1568).** The module is `Brownfield/S2B/TotalCj.lean` (159 lines, sha256 begins `28af25b707d27997`), written by `tools/mk_total.py`, the tool that wrote the other 27 `Total` files; it has not been elaborated.

## What was measured before this pin (build 9, bf-1567, `saltbuild EXIT=0`)
- `attempts/RoomsCj.lean`, written by the new `tools/mk_rooms_one.py` from the text that `mk_total.py --rooms` writes for every program, printed `ROOMS Cj (10, (53, 2)) 1`. The row `Cj 10 53 2` of `tools/rooms.tsv` was made from that line by a command, not typed. bf-1567 is a measurement: it had no prediction.
- `mk_total.py` has one entry more in `ALREADY`: `CJV.cj_claim` is totalised where it is proved (GreenCjJ4.lean), so TotalCj.lean has no `totalise` command of its own. `mk_total.py --check` reads EQUAL with the file in the tree; a dry run of all 28 files differed from the tree in TotalCj.lean alone.
- `check_generated` after the file: 2 modes not rc 0, `mk_closed` (no closed call of `cjson_minify_x86_value`: the witness's stage) and `mk_fast` (FastCj.lean and FastCheckA.lean differ: the fast form's stage). It was 3 before; `mk_total` is rc 0 now.

## The statements (read whole by me in the file, not yet by Lean)
- `cj_typed_halts`: on the transfer theorem's premises (a closed text s of bytes 1 to 255 for which the SPEC has an answer, json's region the |s| + 1 cells of s and its NUL, a disjoint frame, a well-formed store), a source run of the typed instance that returns EXISTS.
- `cj_roomy`: `RT.roomy 10 53 2` of the program's code is `true`, by the kernel.
- `cjson_minify_x86_value_total`, `cjson_minify_x86_out_total`: the two x86 theorems with the premise of a returning run replaced by `∃ σ'`. The alternative of a resource exit is still there.
- `cjson_minify_x86_value_reaches`, `cjson_minify_x86_out_reaches`: with two premises more (`8 * 53` bytes of ENV, `16 * (2 + 2) + 8` bytes of stack) and WITHOUT the resource exit: the compiled code ends at a done state with the declared 0 and, for `_out`, with the SPEC's buffer in json's |s| + 1 cells.

| id | prediction |
|---|---|
| T1 | bf-1568, the one target `Brownfield.S2B.TotalCj`: `saltbuild EXIT=0`, 0 error lines |
| T2 | exactly 1 `Built` line, TotalCj's. Its six imports are in what bf-1565 built (S2B/X86OutCj imports S2B/X86KvOut, which imports S2B/TotalKv, which has the first three) |
| T3 | 6 axiom lines of its own: `cj_roomy` on `[propext]`, the five others each on `[propext, Classical.choice, Quot.sound]` |
| T4 | no `totalise:` line from TotalCj.lean |

**Where I am least sure.** `cj_typed_halts` is one application, `TH.halts_of_link … (CJV.cj_claim.tot json s out hT hm) hP hd hwf`, that nobody has elaborated: if the twin's statement is not in the form that `halts_of_link` takes, T1 fails there and the four theorems behind it with it. `cj_roomy` asks the kernel to evaluate what bf-1567 evaluated as compiled code; the kernel may be slow, or stop at a depth. T2: the olean of S2B/TransferCj is older than its source by the file's date; bf-1565 replayed it all the same, and I expect the same.

## What a green would and would not show
- **No closed store is shown to meet the premises**, of these theorems or of the two they are made from. `_reaches` says "ends at a done state" of every machine and store that meet them; until one is shown, that may be of none. The witness is the next stage.
- Nothing bounds the number of steps. `σ'` is under `∃`: it is the source run's last store, and only the value's relation speaks of it.
- The 0 is DECLARED: the C function returns nothing.
- The numbers 10, 53, 2 are shown to SUFFICE (the Boolean is true). That each is the least is not claimed and not built.
- No red is in this build. A changed statement of a `_total` or `_reaches` theorem would be one more build, not made here.

## Wrong if
The file that bf-1568 builds has another sha256 than the one above; `mk_total.py --check` does not read EQUAL at the commit that holds the log; the predictions' commit is not an ancestor of that commit.
