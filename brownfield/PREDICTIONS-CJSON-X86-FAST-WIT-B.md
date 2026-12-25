# PREDICTIONS-CJSON-X86-FAST-WIT-B: cJSON_Minify's program after the pass of FieldReads.lean at the one text " a", which the function shortens: a closed call of its out theorem, written out, and one red with the old buffer (row 1053)

2026-12-24, the 383rd vir head, local branch `row1053`. **Written and committed before builds 16 and 17 of at most 28 (bf-1574, bf-1575).** Neither file has been elaborated.

**The limit of this stage, first.** One text, " a"; one store, one layout, one machine: the second witness's (bf-1570). No machine is run: the theorem says that there are a number of steps and a done state, and names neither. The red is of a proof term for a statement; it shows that Lean does not accept this call for that statement, and nothing about any other done state.

## What is built
Two files, each built alone, both written by the new `tools/mk_cjson_fast_wit.py` (134 lines) from the text of `Brownfield/S2B/X86WitCjB.lean` (green at bf-1570) and of `Brownfield/S2B/FastCj.lean` (green at bf-1573):
- `attempts/CjsonFastWitB.lean` (34 lines, sha256 begins `8cceab71f6de9c4b`), namespace `Brownfield.S2BX.R1053F`.
  - Line 14, `closed_call Brownfield.S2BX.cjson_minify_x86_out_fast as out_fast_b from` the text of the second witness's call of the OLD out theorem (its `cjson_minify_x86_out_runB`: the text " a", the store `σCjB` with the empty frame, the layout `layCjB`, `ilen15`, `base0`, the machine `cpuCjB`). As at bf-1573, the command makes the context and the program anew from the fast theorem's own equations, and the four facts about the code are the kernel's evaluation of the program after the pass, here against `layCjB`.
  - Line 22, `out_fast_b_stated`: the second witness's stated theorem with the context and the program after the pass in place of `CCj` (once) and `PCj` (three times), proved by the name `out_fast_b` (line 28). Its out clause: for i < 3, the CPU's 8-byte word at json's cell i reads `[97, 0, 0]` at i.
- `attempts/CjsonFastWitBReds.lean` (41 lines, sha256 begins `c0c228c65421849f`), namespace `Brownfield.S2BX.R1053FR`: the same command (line 14); `stated_K` (line 20), the stated theorem again, a control; `stated_O` (line 29), the stated theorem with `[32, 97, 0]`, the three words of the START, in the out clause, proved by the same name at line 35. **Red.** The two statements differ in that one list and in nothing else (one line of five, by `diff`).

## Predictions
| id | prediction |
|---|---|
| B1 | bf-1574 (`attempts/CjsonFastWitB.lean`): `saltbuild EXIT=0`, `saltbuild COUNTS err=0`, 0 `Built` lines |
| B2 | bf-1574 prints one line `CLOSED Brownfield.S2BX.R1053F.out_fast_b: the program's facts evaluated; decided: [hEnv, hStk]`, at 14:0 |
| B3 | bf-1574's `#check` line (32:0) prints `Brownfield.S2BX.R1053F.out_fast_b : ∃ σ' mm ws m',` with no arrow before the `∃`: no premise is left |
| B4 | bf-1574: 2 axiom lines of the file's own (33:0, 34:0), each among `propext`, `Classical.choice`, `Quot.sound`; no line of the log names `sorryAx` |
| B5 | bf-1575 (`attempts/CjsonFastWitBReds.lean`): `saltbuild EXIT=1`; exactly 1 error line, at 35:2, a `Type mismatch`; 0 `Built` lines |
| B6 | bf-1575: one `CLOSED` line at 14:0 with B2's text for `Brownfield.S2BX.R1053FR.out_fast_b`; 3 axiom lines of the file's own (39:0 to 41:0): `out_fast_b` and `stated_K` among the three standard axioms, `stated_O` names `sorryAx` |
| B7 | each build: under two minutes from the wrapper's start line to its end line, and no lean process over 12 GB of footprint. bf-1573 took 41 s and 1.99 GB for four such commands, two of them on the program after the pass |

## Where I am least sure
1. **`layCjB` for the program after the pass.** bf-1573 decided the two needs and the stub's address against `layZ`. The second witness says that `layCjB` has the same numbers in those fields and proves its own facts from `layZ`'s by a comparison; here the kernel evaluates them against `layCjB` itself, whose live set is a predicate and not a list. I expect it to read the two fields without touching the live set. If not, the command stops at 14:0 in both files.
2. **`out_fast_b_stated`.** The call's type has `sCjB.length + 1` where the statement has 3, and the SPEC's region at " a" where it has `[97, 0, 0]`; Lean has to unfold both while it compares the types, as it did for the old program at bf-1570. New here: the context and the program are written out as terms (the old statement had two names). They are the same text on both sides; if Lean unfolds one of them before it sees that, the comparison may run long or stop at a limit, and line 28 is red with another message.
3. **B5's site and count.** At bf-1571 the same change on the old program's stated theorem gave one `Type mismatch` at the proof term. A limit reached while Lean looks for a way to make the two lists agree would give another message, or a second one at the declaration (bf-680).
4. **B6's `sorryAx`.** A failed theorem has printed "does not depend on any axioms" before (bf-680); at bf-1571 the three failed ones named `sorryAx`.
5. **B3's wording.** I took the form of the line from bf-1570's log, for the old program.

## What the builds would and would not show
- A green bf-1574: from the machine `cpuCjB`, whose three words at json's cells read 32, 97, 0 (the second witness's `startCjB`, a fact of that memory and not a clause here), the x86 code of the program AFTER the pass reaches a done state with the declared 0, and there the three words read 97, 0, 0. With bf-1573 that is: the fast theorems are about something at a text that the function has to change.
- The red: the same call does not prove the statement with the start's three words. `stated_K` beside it shows that the copy of the statement and the namespace change nothing.
- **Not shown:** that no done state holds the old buffer (the number of steps is under `∃`); what either program does at another text, another length word or another layout; how many steps the program after the pass takes; anything about bytes (`ilen15` counts every instruction as 15).
- The green file has no second green beside the old buffer's falsity (the old program's reds file had one, `stated_N`); it is not repeated here.

## What was measured before this pin (no Lean ran)
- The tool's `--sites` run and the two files in the tree give the same two sha256 values; the files were written once, by the tool, each opened so that an existing file refuses.
- Seven mutants of the tool, each one replaced text, each refused and wrote nothing (they ran in the mode that cannot write): a call head that the module does not hold; a new buffer that the stated theorem does not hold; `PCj` counted twice; `CCj` counted twice; a fast theorem of another name; the old buffer equal to the new; the call asked at another length model. The control beside them, the tool as it is, was rc 0. The sixth was not refused by the first draft of the tool; the check was added before the files were written.
- `tools/prebuild.py bf-1574` on the two files: rc 0. The log's name is free; 0 findings of opened names; 56 compare modes and 3 diffs fresh; no name twice in 580 modules (19 older than their source).
- Read whole by me after it was written: the green file, and the red's two statements by `diff`.

## Wrong if
A file that bf-1574 or bf-1575 builds has another sha256 than the one above (the log's header prints it); the tool, at the commit that holds the logs, gives other values in its `--sites` run; the predictions' commit is not an ancestor of the commit that holds the logs; bf-1575 was built although bf-1574 was not `EXIT=0`.
