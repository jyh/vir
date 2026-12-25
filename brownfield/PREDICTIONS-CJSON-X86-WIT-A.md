# PREDICTIONS-CJSON-X86-WIT-A: cJSON_Minify's x86 theorems at one closed text, "a", where the function has nothing to remove (row 1053)

2026-12-24, the 376th vir head, local branch `row1053`. **Written and committed before build 11 of at most 28 (bf-1569).** The module is `Brownfield/S2B/X86WitCj.lean` (159 lines, 26 declarations, sha256 begins `8de7250cf4fa8780`), written by the new `tools/mk_cjson_wit.py`; it has not been elaborated.

**The limit of this stage, first.** The text "a" is one byte, 97, and its NUL. It has no white space and no comment, so the SPEC's answer is the text itself and the buffer after the run is the buffer before it. A green shows that the premises of the theorems can be met together, at one text, one store, one layout and one machine. It does not show the compiled function changing a byte: a program that returns 0 and leaves the buffer alone meets the conclusion at this text too. A text that the function shortens is the next stage and is not in this build.

## What was measured before this pin (no Lean ran)
- The tool, run twice into empty folders, wrote the same file (the two differ only by a docstring that I changed between the runs); the file in the tree is the second, byte for byte.
- What the tool splices and does not type: the code facts from `S2B/CodeDn.lean` (53 token renames in three rules, and the two needs stated against the layout's buffer, `≤ layZ.bufN`, in place of CodeDn's 21 and 39); the stub's and the return address's facts from `S2B/X86WitDn.lean`; the stated form of the out theorem from `S2B/TotalCj.lean` with five replacements. The argument list of the eight calls is one string of the tool.
- `tools/prebuild.py bf-1569` on the file: the log's name is free; 0 findings of opened names; no name twice in 281 modules. Its `generated` check is refused as before this stage, 2 modes not rc 0: `mk_fast` (FastCj.lean and FastCheckA.lean differ) and `mk_closed`, whose line is now `DIFFERS: ['ClosedCj.lean']` and was "no closed call": it finds the two calls that it reads (`cjson_minify_x86_value_runA`, `cjson_minify_x86_out_runA`) and has no ClosedCj.lean to compare. Both wait for the fast form.
- The file imports 22 modules that TotalCj does not (itself, X86WitZv, BytesBound and what they import). Each of the other 21 has a compiled file that is not older than its source. That is a date, not a hash.

## What the file holds (read whole by me, not yet by Lean)
- The text `sCjA = [97]`; `textCjA` (every byte is 1 to 255); `miniCjA` (the SPEC's answer is `[97]`); `regionCjA` (the count's store σZ, two cells 97 and 0 at 0x0C000000, is the buffer of the text and its NUL); `driverCallCjA` (the count's machine cpuZ at the length word |s| + 1).
- The code facts for `eTyCj` at ilen15 (every instruction counted as 15 bytes) and base0: the size bound, the canonical addresses, the two needs against layZ's buffer of 64 words, the stub's return address, the return address.
- Eight calls, one for each theorem of the chain: `cj_noFaultPV`, `cj_typed_halts`, `cjson_minify_x86_value`, `cjson_minify_x86_out` (in these two the source run stays open), `_value_total`, `_out_total`, `_value_reaches`, `_out_reaches`. The last two leave no hypothesis.
- `cjson_minify_x86_out_reaches_a_stated`: the last call's statement written out, with the two cells as `[97, 0]`.

| id | prediction |
|---|---|
| W1 | bf-1569, the one target `Brownfield.S2B.X86WitCj`: `saltbuild EXIT=0`, 0 error lines |
| W2 | exactly 1 `Built` line, X86WitCj's |
| W3 | 20 axiom lines of its own, one for each `#print axioms` of the file; each names no axiom, or axioms among `propext`, `Classical.choice`, `Quot.sound` only; none names `sorryAx` |
| W4 | the `#check` line prints `cjson_minify_x86_out_reaches_a` with a type that begins `∃ σ' mm,`: no premise is left |

**Where I am least sure, one declaration each.** A red at any of these is a finding about the route, not about the theorems.
1. `needMainCj`, `needTblCj`: the needs of cJSON's code are UNMEASURED. If one is above 64, the statement is false at layZ and the kernel says so; then "a" needs a layout of its own with a larger buffer.
2. `stubCj`: layZ's stub address 0x400023 was set for the count's program. It holds here only if the stub's head does not depend on the program.
3. `boundCj_lt`: the kernel evaluates BytesBound's sum over cJSON's code. It did so for a larger program (CodeDn); the time here is unmeasured.
4. `regionCjA0`: `omega` must find that a cell of a two-cell region at p0Z is p0Z or p0Z + 1, and the kernel must evaluate `bufAt` at an address near 2^27.
5. `regionCjA`, `driverCallCjA`: each is the count's fact given again, accepted only if Lean unfolds `[97].length + 1` to 2 and `[97] ++ [0]` to `[97, 0]` while it compares the types.
6. `cjson_minify_x86_out_reaches_a_stated`: accepted only if `CJM.region [97] [97]` unfolds to `[97, 0]` in the same way, under the quantifier over i.
7. W2: an import whose compiled file is in date but whose inputs changed is built again; then there are more `Built` lines, and W2 is wrong while W1 may hold.

## What a green would and would not show
- It would show that none of the eight theorems is about nothing: one closed text, store, frame, layout, program and machine meet every premise of each, the two premises of room included.
- **It would not show that the function does its work** (the limit above). The red of bf-1566 that keeps the old buffer in the out clause states a TRUE sentence at this text.
- One text, one store, one layout. ilen15 is a counting of instruction lengths, not x86's encoding; the bytes of the program are another row's object.
- The out clause reads the CPU's memory in json's two cells at the done state. Nothing is said of any other cell. That the machine's memory held 97 and 0 there at the start is the definition of the count's memZ, not a clause of a theorem here.
- The 0 is declared: the C function returns nothing.
- No red is in this build. The count's red for a witness, the length word written wrong, has no twin here yet.
- Read by the author alone.

## Wrong if
The file that bf-1569 builds has another sha256 than the one above; `tools/mk_cjson_wit.py`, run into an empty folder at the commit that holds the log, writes a file that differs from the one in the tree; the predictions' commit is not an ancestor of that commit.
