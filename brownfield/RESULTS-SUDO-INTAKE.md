# STATUS-vir row 541: the narrowed sudo object at T's intake and natively — results against PREDICTIONS-SUDO-INTAKE (8fbd9c7)

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`. The order of commits:
- the object (cd6eb4f);
- the predictions (8fbd9c7), before any T run on the narrowed files, any native build and any harness;
- the harness, the runner and the locator (08a4c5d), before their first run;
- then the runs.

T was unchanged throughout: `git diff 17d563d HEAD -- tools/llvm2s1.py` is empty. **No T change, no Lean and no build in this file.**

## The runs (each re-drives from the committed files)
- **T:** `python3 -I tools/t_modes.py tools/llvm2s1.py object-SUDO/<f>.O0.ll`, writing object-SUDO/T-<f>.out for each of the four
  files.
- **SI1's location, by a second method:** `python3 -I tools/sudo_ret_locate.py tools/llvm2s1.py object-SUDO/<f>.O0.ll …`, writing
  object-SUDO/T-ret-locate.out. The tool changes the INPUT at the return only (`ret ptr %N` → `ret i64 0`, and the define's
  return type with it) and runs T in all 16 modes. It also runs an unmutated control.
- **Native:** `python3 -I tools/run_asan_sudo.py object-SUDO <outdir>`, writing object-SUDO/ASAN-sudo.out. It ran twice into two
  scratch directories, with identical lines both times. Each line is classified from the run's own ASan report and the
  harness's RANGES line; nothing in it is typed.

## Scores
| id | measured | verdict |
|---|---|---|
| SI1 | p1 and m2: **0 accepted, 16 rejected**, every run `a pointer used as a value`. T-unescape_one.out and T-unescape_one_m2.out are byte-identical (sha256 ae609885…). **Location:** with ONLY the return changed, both files are **ACCEPTED in all 16 runs**. The unmutated control reproduces the 16 refusals. So the return is the one refusal, and every earlier instruction is accepted. | **HOLDS** |
| SI2 | p2 and m1: **0 accepted, 16 rejected**, every run `pointer difference on a region of None (only i8 cells, where a byte is an element): %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast`. The two outputs are byte-identical (sha256 19ffdd63…). The ret mutant leaves the refusal unchanged, as it must: it sits before the return. | **HOLDS** |
| SI3 | **Measured on p1 and m2:** both contain G4 (`from[1]`) and G5 (`*--to = '\0'`), and the ret mutant accepts them whole. So G4 and G5 are not refusals there, and G3 does not occur in any of the four files (none stores a gep of a parameter). **Not measured:** the remainder for p2 and m1 (after G6a, G8 at `store ptr null`; in the non-layer runs, the wrapping `sub`). T stops at its first refusal, so those are scored when T changes. | **HOLDS where measured; the p2/m1 tail is OPEN** |
| SI4 | **All 16 cells as predicted** (ASAN-sudo.out). Every report is `heap-buffer-overflow`, of size 1. p1: W1 READ from+2 (0 bytes after a 2-byte region), W2 WRITE user_args+2 (0 bytes after a 2-byte region), W3 WRITE user_args+1 (0 bytes after a 1-byte region). m1: W1 READ from+2. m2: W3 WRITE user_args+1. Every other cell is a clean RESULT: W0 `78 79 7a 00` (`xyz`) in all four files; `5c 00` (`\`) for p2 on W1/W2 and m2 on W1/W2; NULL for p2 on W3 and m1 on W2/W3. | **HOLDS** |
| SI5 | The claims to price (p2's triple with no sizing equation; m2's under the caller's sizing; p1 and m1 refuted in the term). No proof is in this file. | **OPEN** (the next acts) |
| SI6 | **Natively, as predicted:** m1 fails W1, the CVE's shape. m2 passes W0–W2, which all keep the caller's sizing (size = strlen + 1), and fails W3 alone, the only witness that drops it. So the maintainers' `from[1] != '\0'` is what closes CVE-2021-3156. Their room checks close only a mis-sized buffer, which sudo's caller never builds. The term-side half rides on SI5. | **HOLDS natively; the term half is OPEN** |

## What the narrowed object is now known to keep (SURVEY-SUDO's "what would show this survey wrong", read)
- **Both halves of the bug, natively, on the narrowed p1:**
  - the READ past the argument (W1, from+2);
  - the WRITE past user_args (W2, user_args+2). W2 needs bytes after the argument's NUL, as sudo's contiguous argv has.
- **The extraction differs from the upstream lines by D1, D3, D4 and D5 only.** extract.py makes each change by a rule and refuses
  any other blob. The pinned unescape.c and unescape_fixed.c are unchanged (SHA256SUMS).

## What T needs for this object (SI3, corrected against SURVEY-SUDO)
- **G6a**, an ORDER defect: T fixes a region's element type at its first access in program order. A pointer difference that
  precedes the region's first access is refused although its region is i8. The design must not depend on block order (e.g. the
  check deferred to the end of translation).
- **G7**, a returned pointer: `ret ptr` is refused (`a pointer used as a value`). It is new to the campaign: adler32 and strlcpy
  return integers.
- **G8**, a NULL pointer stored into a pointer slot (`return NULL;`, p2 and m1 only), read as `operand 'null'`. It is new too: T's
  only null so far is C2's folded compare, where a region pointer is never null.
- **Not** G3, G4 or G5. The full argv object's G1 (pointer-holding memory, an object change, his) and G2 (libc calls) remain
  recorded and not taken.

## What this does NOT claim
- That T is correct, or that any triple holds. No term was printed for any of the four files, and nothing was proved.
- That the native runs prove anything beyond their 16 cells. ASan is an instrument, one per witness, on one machine (Apple clang
  21, macOS, arm64). It bounds no input it did not run.
- Anything about sudo beyond the narrowed loop: the MODE_RUN half of the fix is outside the loop, and outside this object.

**What would show this file wrong:** a T output that differs from its committed .out on re-drive at the same T, an ASan line that
differs in its classification on re-drive, or a narrowed file that is not what extract.py writes from the pinned blobs.

## Addendum 1 (2026-12-01, the 120th vir head): SI3's tail, scored when T changed (row 542, RESULTS-T-SUDO, a41be8e)
- **SI3's tail HOLDS on counts and modes, and is FALSE as written on m1's SSA name.** With G6a, G7 and G8:
  - p1 and m2 are ACCEPTED in all 16 runs;
  - p2 and m1 are ACCEPTED in the 8 layer runs, and refused in the 8 non-layer runs at the wrapping `sub`, `sub without nsw/nuw`.
- The pinned text names `%14` for both. m1's names `%12`: m1 lacks the `from[1] != '\0'` load pair, so its numbering shifts by
  two (object-SUDO/T542-unescape_one_m1.out).
- **The order SI3 read is confirmed by the mutants** (RESULTS-T-SUDO TS6). With G8 undone and the other two kept, p2 and m1 are
  refused at `operand 'null'` in the layer runs. So G8 is the next refusal after G6a, as read.
- **SI5 and SI6's term half:** T's reference interpreter now runs the term on W0–W3 and agrees with every native cell (TS7). The
  Lean triples are row 543's.
