# RESULTS-CARES-CALLER-IMAGE: on a table of lengths from 1 to 15, the caller's sixteen instructions and its call (row 1147) are found in ONE program with the count's code and a name writer's of c-ares 1.11.0, and its seventeen steps are steps of that program (row 1150)

Scored 2026-12-22 by the 359th vir head against PREDICTIONS-CARES-CALLER-IMAGE (the pin: commit b204cd6b, 22:47:25; bf-1547 starts 18 seconds later). Step 2 of PRICE-CARES-CALLER-CODE. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

**In one sentence** (`caller_in_img3`, `caller_called_img`, `Brownfield/S2B/CallerImage.lean`): for a table of instruction lengths from 1 to 15, a name of `len` cells and ANY program q, the program `img3 ilen len q` (the caller's list placed at 0x2000E0000000, then q's code list) holds the caller's sixteen instructions and its call at that address, and a machine that stands there, not stopped, with Lu in the answer cell and the name in its cells (at most 2^20), is after 17 steps OF THAT PROGRAM the writer's machine at its call; with q one of row 1143's two images, every instruction of the count and of that name writer is still fetched at its address.

## The score

| | Predicted | Measured | |
|---|---|---|---|
| CI1 | the module green at its FIRST build, 0 errors in both of Lean's orders | bf-1547: `saltbuild EXIT=0`, `COUNTS err=0`, one `Built` line (10 s; the run 28 s) | **HOLDS** |
| CI2 | 9 own `#print axioms` lines, each on a subset of the three; no `sorryAx` | 9 lines (log lines 4843 to 4851), each `[propext, Classical.choice, Quot.sound]`; `sorry` occurs 0 times in the log | **HOLDS** |
| CI3 | no statement of the pin changes | the module is the pinned file, byte for byte (sha256/16 1ab1e7a1a212930c before and after; no edit between the pin and the build) | **HOLDS** |
| CI4 | the reds: `EXIT=1`, exactly two errors, at 21:2 and 53:72, both `omega` | bf-1548: `saltbuild EXIT=1`, `COUNTS err=2`, errors at 21:2 and 53:72 and nowhere else, each "omega could not prove the goal" (`python3 -I tools/caller_image_sites.py . logs/bf-1548.log`, which derives the two sites from the reds file: "exactly the two sites: True") | **HOLDS** |
| CI5 | no file that was there is edited | new: the module, the reds, the two pages, two logs | **HOLDS** |

Two Lean runs, the price page's 2. None of the three "less sure parts" of CI1 failed.

## What is new in it

- **One program holds all three.** `img3U ilen len` and `img3C ilen len`: the caller's list at `AH` = 0x2000E0000000, then the count's code, then one name writer's. Row 1147's closed call was on a program that held the caller alone; row 1143's images held no caller.
- **The caller is found for EVERY second part** (`caller_in_img3`): the caller's list stands first in the code list, so the lemma for the first part of a list finds it, and nothing is asked of q. The count and the writers are found behind it (`count_in_img3U`, `writer_in_img3U`, `count_in_img3C`, `writer_in_img3C`) because no pair of the caller's list stands under `AH` and the three `_range` theorems of row 1138 put the count and the writers under it.
- **The address behind the call is canonical** (`ret_canonical`), for every table of lengths of at most 15. RESULTS-CARES-CALLER had it as a limit that nothing showed it.
- **`caller_called` at the image** (`caller_called_img`), with its premise on the program discharged; and one closed call (`caller_called_img_closed`): on `cpuH` and the name `\.`, the fourth argument cell holds the pattern before and 2 after 17 steps of `img3U`.
- The closed lines: at s4/'s table and three cells, the caller is found in both images, the stub's first instruction of the count and of each writer is fetched at its base in both, and the return address is canonical.

## What it does not say

- **NOT ONE RUN.** Nothing here runs from the count through the caller into the writer. That the count's run ends at `AH` is not said: the machine at `AH` is a premise of `caller_called_img`. The writer's run from its call is row 1143's, a run of another program; the containments here are what a later row needs to carry it over. One run of the image is step 3 of the price page.
- **Not one image for every name.** The name's number of cells is an immediate of the caller, so `img3` takes it: one image per length.
- **Not that the image holds nothing but the three lists.** The containments go one way.
- **Not the library's image, and not bytes.** `AH` is this file's choice (above the bound that the tree has for the count's code, under the data of s4/). A program is a list of (address, instruction) pairs. The caller's size is bounded (at most 255 bytes) and not computed. No byte ran on a processor.
- **The closed call does not show that the count's or the writer's code is used**: its 17 steps are the caller's. That those codes are in the same program is shown by the four general containments, not by a run; the FOUR closed fetches at the bases (this line said six) show only that their premise can be met at one address each, and all four read the same instruction, the stub's first, which the count and both writers share: a closed fetch does not tell which writer an image holds.
- **The reds.** R1 (`≤` for `<` in `caller_not_under`): `omega` finds the bound consistent with an address at `AH`. The red shows that the proof text does not give the mutant; that the sentence is false (the caller's first pair stands at `AH`, by the text of `asm`) is stated by no theorem here. R2 (the caller at 0x2000A0000000): `omega` names an address from 0x2000A0000000 to 0x2000C0000000 that the count's bound allows. **R2's sentence may well be TRUE**: the bound is an upper bound and the count's code is far smaller; the red shows only that the bound which the tree has does not give the containment for a caller placed there.
- No mutant reaches `caller_in_img3`, `ret_canonical` or `caller_called_img`.
- **Read once by a non-author** (row 1152, 2026-12-22: the texts, the logs and the two tools; nothing built): no HIGH, no MEDIUM, 2 LOW. One LOW is taken in the line above. The other is a Lean comment (line 5 of the module's header leaves out that the name has at most 2^20 cells; the docstring and this page have it) and waits for a build: row 1154.
- **The call could not be 5 bytes from `AH`** (found by the read of row 1151): the model's call takes any canonical target, and `AH` stands 3.5 GiB above the writer's base, beyond a 32-bit distance. RESULTS-CARES-ONE-RUN has the limit whole.
- **Since row 1151 the first limit of this list is met elsewhere:** RESULTS-CARES-ONE-RUN has the one run of this image, from the count's call to behind the writer.

## The files
New: `Brownfield/S2B/CallerImage.lean`; `attempts/CallerImageReds.lean`; PREDICTIONS- and RESULTS-CARES-CALLER-IMAGE; `logs/bf-1547.log`, `logs/bf-1548.log`; `tools/caller_image_sites.py` (the reds' two sites from the file, and a log against them; it was run for the pin from outside the tree and is added with this page, unchanged). The opened-name census (`tools/open_census.py`) read 0 findings on both Lean files before the pin.
