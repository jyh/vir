# PREDICTIONS-CARES-CALLER-IMAGE: on a table of lengths from 1 to 15, the caller's sixteen instructions and its call (row 1147) are found in ONE program with the count's code and a name writer's of c-ares 1.11.0, and its seventeen steps are steps of that program (row 1150)

Pinned 2026-12-22 by the 359th vir head, on 7ab8f154, before the first build of `Brownfield/S2B/CallerImage.lean` and before the first run of the reds. It is step 2 of PRICE-CARES-CALLER-CODE. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**NOTHING HERE WAS ELABORATED BEFORE THE PIN.** The module (162 lines, sha256/16 1ab1e7a1a212930c) and the reds (55 lines, sha256/16 ff0a4263da5d3bca) are written by hand; no line of either has been seen by Lean. A first build that is red by a slip of proof text is no falsifier. A STATEMENT that has to change is one, and so is a build count over the price.

**The question.** `caller_called` (row 1147) is about ANY program in which the caller's list stands at `rip` (`CodeAt`). Its closed call is on a program that holds the caller ALONE. The two images of row 1143 hold the count's code and one writer's, and no caller. Is there ONE program that holds all three, in which the caller's list is found and the count's and the writer's instructions are still fetched at their addresses?

**The way taken.** The caller's list is placed at `AH` = 0x2000E0000000 and stands FIRST in the image's code list; the code list of row 1143's image follows. `AH` is above the range that the tree's bound leaves to the count's code (it ends at most 2^30 above 0x200080000000) and under the data of s4/. So the caller is found by the lemma for the first part of a list (no bound is needed), and the count and the writer by the lemma for the second part, which needs one fact: no pair of the caller's list stands under `AH`. Every lemma used is in the tree (`at?_app_left`, `at?_app_right`, `asm_at_ge`, `bytes_le_of_len`, `codeAt_asm`, the three `_range` theorems, `canonical_of_lt`).

**The statements that are pinned** (`ilen` is a table of instruction lengths, `len` the name's number of cells, q any program; `img3 ilen len q` has the code list: the caller's list placed at `AH`, then q's).
- `caller_in_img3`: for `1 ≤ ilen o ∧ ilen o ≤ 15` for every `o`, every `len` and EVERY q: `CodeAt` of the caller's seventeen at `AH` in `img3 ilen len q`.
- `under_in_img3`: for `ilen o ≤ 15`: at an address under 0x2000E0000000, `img3 ilen len q` fetches what q fetches.
- `count_in_img3U`, `writer_in_img3U`, `count_in_img3C`, `writer_in_img3C`: for `ilen o ≤ 15`: every instruction of the count (`PKr`), of the writer without checks (`PRu`) and of the writer with checks (`PR`) is one of the image (`img3U` is `img3` over row 1143's `imgU`, `img3C` over `imgC`), at the same address.
- `ret_canonical`: for `ilen o ≤ 15`: the address behind the call, `AH` + the bytes of the sixteen + 5, is canonical. (Row 1147's page had as a limit that nothing showed it.)
- `caller_called_img`: on the first premise, for every q, every name l of at most 2^20 cells and every Lu: a machine that is not stopped, has `rip` = `AH`, Lu in the answer cell and l in the name's cells, is after 17 steps of `img3 ilen l.length q` the writer's machine at its call (`Called l Lu R`, R the address behind the call), with memory `callerMem`. The conclusion is `caller_called`'s, word for word, at this program.
- `caller_called_img_closed`: on `cpuH` (TwoPass.lean's `cpu2` with `rip` at `AH` and a 2 in the answer cell) and the name `\.`: the fourth argument cell holds the pattern before, and after 17 steps of `img3U` the machine is `Called` with a buffer of 2 and the fourth argument cell holds 2.
- Seven closed `example` lines at s4/'s table and `len` = 3: the caller found in both images; the stub's first instruction of the count and of each writer fetched at its base in both; the return address canonical.

| | Prediction |
|---|---|
| CI1 | `Brownfield/S2B/CallerImage.lean` builds: `saltbuild EXIT=0`, 0 errors in both of Lean's orders, at the FIRST build. **The less sure parts**, each a slip of proof text if it fails and no falsifier: that `rfl` closes the two length facts (17 and 16); that `omega` closes `ret_canonical` after two rewrites of a sum's `toNat`; that the closed call takes CallerCode.lean's `ansC` and `cellsC` (proved for `cpuC`) for `cpuH`, whose memory is the same term. |
| CI2 | 9 `#print axioms` lines of the module's own, each on a subset of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. |
| CI3 | No statement of the pin changes between this commit and the green build (`git diff` of the module's lines that begin `theorem`, `def`, `example` or four spaces of a statement: none). |
| CI4 | The reds, ONE audit of `attempts/CallerImageReds.lean` after the module is green: `saltbuild EXIT=1`, exactly TWO errors, at 21:2 (R1: the last `omega` of `caller_not_under` with `≤` for `<`) and at 53:72 (R2: the `omega` that must put an address of the count under 0x2000A0000000). Both are `omega` saying that it could not prove the goal. The sites are derived from the file by a script. |
| CI5 | No file that was there is edited: new are the module, the reds, this page, the results page and the logs. |

**Price:** the price page's: 2 Lean runs (the module, the reds). A stop at 4.
**What would show it wrong:** a statement of the pin that has to change; a premise that has to be added (above all one on q, or on the place of the count's or the writer's code beyond the three `_range` theorems); an axiom beyond the three; a mutant green; a build count over 4.
**What it will not say:**
- **Not one run.** That the count's run ends at `AH`, and that anything runs from the count through the caller into the writer, is step 3 of the price page and a later row. Here the machine at `AH` is a premise, and the writer's run from its call is row 1143's, of another program.
- **Not one image for every name.** The name's number of cells is an immediate of the caller, so `img3` takes it: one image per length.
- **Not that the image holds nothing but the three lists.** The containments go one way.
- **Not the library's image, and not bytes.** `AH` is this file's choice. A program is a list of (address, instruction) pairs; the size of the caller is bounded by 255 bytes and not computed. No byte ran on a processor.
- **Nothing that the mutants' sentences are false.** R1's sentence is false if the caller's first pair stands at `AH`, which the definition of `asm` gives by its text and no theorem here states. R2's sentence may well be TRUE: the count's code is bounded by 2^30 bytes and is far smaller, so it may not reach 0x2000A0000000; the red shows only that the bound that the tree has does not give the containment for a caller placed there.
- **Read by nobody but its author** when it is scored.
