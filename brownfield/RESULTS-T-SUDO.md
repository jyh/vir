# STATUS-vir row 542: T learns G6a, G7 and G8 — results against PREDICTIONS-T-SUDO (987b13b)

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`. The order of commits:
- predictions (987b13b);
- fixtures and tools (7c3e95e);
- TS1's red log (413b745), at T = 17d563d's bytes;
- the T change with its green logs (a41be8e);
- TS5 and TS7 outputs, and the mutant script (391e054), before the mutant run;
- then the mutant run (logs/t542_mutants.log).

No Lean in this row.

## The change (tools/llvm2s1.py, +54 −6)
- **G6a.** A pointer difference whose region has no element type yet in program order is recorded. The i8 test runs at the end of
  translation, against the region's ONE type, with the old message. A type already known is tested where it is met, as before.
- **G7.** `ret ptr %x` into a PARAMETER's region returns `pair (bool true) o`. The region is named in info `ret_region` and in the
  GENERATED header.
- **G8.** A NULLABLE slot (one that receives `store ptr null`) carries one bool flag, last in the layout. A load from it is a
  nullable pointer. Its only accepted use is `ret`: `ite flag (ret (pair (bool false) 0)) (ret (pair (bool true) o))`. Every other
  use falls to T's existing refusals.
- Each is guarded by one line. TS6's mutants undo exactly that line.

## Scores
| id | measured | verdict |
|---|---|---|
| TS1 | At T = 17d563d's bytes (`cmp` with `git show 17d563d:…` equal): **80 runs, all REJECTED**, each fixture in all 16 runs with the pinned message. g6a_diff and g6a_wide: `region of None`. g7_ret: `a pointer used as a value`. g8_null and g8_deref: `operand 'null'` (logs/check_t_sudo.red.log). | **HOLDS** |
| TS2 | **+54 −6 lines** (`git diff --numstat`), within 60. `--selftest`: **0 arms failed** (logs/selftest.t542.log). **But the FIRST CUT failed the selftest:** arm A8 reported `ret_local accepted` (logs/selftest.t542-firstcut.log; that cut is logs/t542-firstcut.diff). A8 is row 474's temporal-safety refuter: `return buf` for a LOCAL array. T frees a local array before the `ret`, so the returned pointer dangles. **The design as pinned was unsound in G7's clause: it named no region kind.** The fix narrows G7 to parameter regions, and A8's local pointer stays refused with its own message. The five fixtures had no local-array shape, so only the selftest could see it. | **HOLDS for the shipped change; the pinned design was FALSE in G7's clause (corrected, disclosed)** |
| TS3 | check_t_sudo: **0 DIFFER**, 320 lines AGREE or AS EXPECTED (logs/check_t_sudo.green.log). g6a_diff, g7_ret and g8_null are accepted in all 16 runs, and agree with C on n ∈ {0, 3, 5, 6, 9, 16} (96 each; g6a_diff's stored cells included). g6a_wide is refused for `region of i32` (16). g8_deref is refused with `load through a non-pointer` (16). | **HOLDS** |
| TS4 | `--wide`: **41 files × 16 modes = 656 runs** (424 accepted by the old T), **0 differ** (logs/diff_t.t542.wide.log). The plant object-SUDO/unescape_one.O0.ll **differs in all 16** of its runs (old rej / new ok; logs/diff_t.t542.plant.log). The tool's default (8 modes, its old population) reports **40 differ**. All 40 are probes/sudo's five fixtures × 8 modes, which the default glob now includes, as it did probes/adler and probes/strlcpy before their rows excluded them by name. 0 differ outside probes/sudo (logs/diff_t.t542.default.log). | **HOLDS** |
| TS5 | p1 and m2: **ACCEPTED 16/16**. p2 and m1: **ACCEPTED in the 8 layer runs**, REJECTED in the 8 non-layer runs at the wrapping `sub` (object-SUDO/T542-*.out). **The pinned text names `%14` for both. m1's refusal names `%12`:** m1 lacks the `from[1] != '\0'` load pair, so its numbering shifts by two. | **HOLDS on counts, modes and construct; FALSE as written on m1's SSA name** |
| TS6 | Each mutant differs from T in exactly ONE line (checked by the script). **M-G6a:** g6a_diff, g6a_wide, p2 and m1 refused `region of None` 16/16. **M-G7:** g7_ret, g8_null, p1 and m2 refused `a pointer used as a value` 16/16; p2 and m1 refused that way in the 8 layer runs and at the wrapping sub in the other 8. **M-G8:** g8_null and g8_deref refused `operand 'null'` 16/16; p2 and m1 refused that way in the 8 layer runs and at the sub in the other 8. **Untouched fixtures score as TS3, values included:** under each mutant, check_t_sudo DIFFERs on exactly its two touched fixtures (32 runs) and AGREEs on the rest (logs/t542_mutants.log). | **HOLDS** |
| TS7 | **32 runs, 0 DIFFER** (object-SUDO/T542-witness.out). Every ASan READ is the term's `load index fault p=0 i=2`. Every ASan WRITE at user_args + k is the term's `store index fault p=100 i=k` with movechk off, and a `load index fault p=100 i=k` with movechk on, which is to's probe. Every clean cell returns `pair (bool true) 0` with user_args's bytes equal to ASan's (`78 79 7a 00`; `5c 00`). Every native NULL is `pair (bool false) 0`. | **HOLDS** |

## Row 542, whole
- **T prints a term for every one of the four narrowed sudo files in the layer modes.** The term's outcome on each witness is the
  native binary's outcome under ASan, cell for cell. The CVE's read and write, and the room check's NULL, are all there.
- **7 predictions. 5 HOLD. TS2 and TS5 hold for what was shipped and measured, each with one clause FALSE as written:**
  - G7's region kind: the selftest caught a soundness defect in the pinned design;
  - m1's SSA name.
- **Lesson, card-worthy:** a rule that lets a NEW kind of value leave a function (here a pointer) must be run against every region
  KIND, not only the kind its fixtures use. A local array dies at the `ret`, so a pointer into it is a temporal bug. The existing
  selftest held that shape; the row's own fixtures did not.

## What this does NOT claim
- That T is correct. T is untrusted; the term is checked here by T's own reference interpreter, and natively by ASan, on the 4
  witnesses only.
- Anything about the non-layer modes for p2 and m1: they stay refused at the wrapping sub.
- That a nullable pointer is modelled anywhere but at `ret`. Every other use is refused, which g8_deref shows.
- Any triple. Row 543 prices them.

**What would show this file wrong:** a log that does not re-drive from the commit it names; a mutant that changes more than one
line; any of the 656 `--wide` runs differing at a41be8e.
