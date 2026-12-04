# STATUS-vir row 708 step 3: c-ares CVE-2016-5180, the COUNT against the WRITER — predictions, pinned BEFORE the census

Written 2026-12-04 by the 164th vir head on local branch `brownfield-layer`, after row 708 step 2 (T's cross-move rule, so the
writer cares_encode has a term in every layer mode; RESULTS-T-CROSSMOVE). **When this file is committed:** tools/cares_native.py
exists and only its `--model` mode has run; no binary of this step has been built and no T term of it interpreted. Every count
below was printed by `cares_native.py --model` (or with `--mutant-fix`), not typed.

## The object and the instrument
- A VERSION is a size function beside the one writer: p1 = object-CARES/cares_count (1.11.0's count, verbatim), p2 =
  cares_size_fixed (1.12.0's `strlen(name) + 2`). The writer is cares_encode (identical in both versions up to `free`, D2).
  Each version's run gives the writer a room of exactly its own size of the name.
- Three axes: the model (transcriptions; the writer's model is the one scored against native in step 2's XM6); native
  (clang -O0 + ASan, the name and the room blocks of exactly their sizes, row 704's ASan options); T (T's layer terms of the
  size function and of the writer, row 704's flags: poison off, nodefault on, movechk on).
- The BUG predicate endsEsc is DEFINED from the name alone, by the writer's own scan: the last label ends in a backslash pair whose
  second byte is the name's last byte, and that byte is '.'; a name on which the writer returns -1 first (an empty label or one
  over 63 bytes) is OFF the bug. Its first cut omitted the 63-byte clause and the model read 1 bug name as EQ (`a`×63 `\.`, whose
  label is 64 bytes); the clause was added BEFORE this pin.
- T agrees with the model on a fault at the same region and offset when its kind is equal, OR when it is the movechk probe's READ
  where native WRITEs (`probe_early`): step 2's XM6 showed that shape on 570 cases of each movechk term (the probe fires at the
  increment `q++` past one past the end, which is C's undefined behaviour, one step before the write ASan reports).

## Predictions
| id | prediction |
|---|---|
| CN1 | Population: 5,471 names (every name of length 0..6 over `a . \ 0xae`, plus 10 boundary names); **191** satisfy endsEsc. The model: **FIX on exactly the 191 bug names, EQ on all 5,280 others**; DIFF, BOTH and BREAK 0. Each of the 191 FIX cases is ONE byte: p1's fault is a WRITE at offset = p1's size, and p2 writes exactly that size + 1. |
| CN2 | Native: the same classes (EQ/off 5,280, FIX/bug 191), its room sizes equal to the model's, **0** disagreements; 191 ASan reports, all p1's, each a WRITE one byte past p1's room. |
| CN3 | T: the same classes, its sizes equal to the model's, **0** disagreements; exactly **191** outcomes agree as the movechk probe (p1's fault on each bug name is the READ at offset = p1's size), and none on p2. |
| CN4 | **Item 5 for c-ares:** off the bug (5,280 names), p1 and p2 return the same value and write the same bytes, on all three axes. The fix changes no value off the bug (DIFF 0, BREAK 0, BOTH 0), unlike sudo's (RESULTS-SUDO-ITEM5: 1,801 values). |
| CN5 | **The red, `--mutant-fix`** (p2's `n + 2` becomes `n + 1`): on each axis, BREAK on exactly **570** names off the bug (the writer then needs one byte more than the room), FIX/bug 191 and EQ/off 4,710; the red fires on both axes. T's probe-shaped outcomes become 191 + 570 = **761**. |

**What would show this file wrong:** a bug name that does not fault under p1, or one that faults under p2; an off-bug name on which
the two versions differ; any disagreement between an axis and the model; a mutant run on which an axis shows no BREAK.
