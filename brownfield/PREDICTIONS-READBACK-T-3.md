# PREDICTIONS-READBACK-T-3 — STATUS-vir row 804: sudo's p1 and B1 unescapes at x86 WITH THEIR OUTPUT (pinned before the builds)

Written 2026-12-06 by the 189th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-776 … bf-779.** The objects are
committed with this file. It is rows 803–804's construction, by a generator that READS the output region from each program's
Transfer theorem.

## The objects
- **`tools/mk_x86_out_gen.py`**: it captures the value theorem's Transfer call from its rewrite line. It finds that theorem by
  name in S2B/ and reads its post's right region `RegionAt BASE LEN (F)) σq` and its pre's old contents. It writes the output
  theorem and a red that claims the old contents. Its printed captures:
  - X86Upj: `upj_value_typed` (S2B/TransferUpj.lean); output `ua`, `Lu` cells, contents
    `put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu`; old contents `fu`.
  - X86Bj: `bj_value_typed` (S2B/TransferBj.lean); the same region and contents form; old contents `fu`.
- **`Brownfield/S2B/X86OutUpj.lean`** (66 lines): `unesc_p1_x86j_out`, from `unesc_p1_x86j_value` (sudo 1.9.5p1, the vulnerable
  unescape). **`Brownfield/S2B/X86OutBj.lean`** (65 lines): `unesc_b1_x86j_out`, from `unesc_b1_x86j_value` (the agent fix B1).
  Each done branch gains: for every i < Lu, the CPU's word at ua's cell i is the unescaped output's byte.
- **Reds:** `attempts/X86OutUpjMutF.lean` (read-back line 60) and `attempts/X86OutBjMutF.lean` (read-back line 59), each claiming
  `fu (ua + i)`.

## Measured before the pin
- Binders IDENTICAL to the value theorem's in both, by tools/check_binders_same.py (logs/out-upj-binders.out, 1,700 characters;
  logs/out-bj-binders.out, 1,667), each with a planted control that DIFFERS.
- Grounding of the value theorems: `unesc_p1_x86j_value` reads GROUNDED (logs/ground-brownfield-x86-hardened-15cb9c0.out line 13);
  `unesc_b1_x86j_value` is grounded by S2B/X86WitBj (row 774, RESULTS-SUDO-B1-X86J-3; AGENT-FIX-SUMMARY's note).

## Predictions
| id | prediction |
|---|---|
| RD1 | bf-776 `Brownfield.S2B.X86OutUpj` and bf-777 `Brownfield.S2B.X86OutBj` (`PRIO=P2 ./logged-build.sh …`): each `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, the theorem on a subset of `[propext, Classical.choice, Quot.sound]`. |
| RD2 | Each output theorem is grounded by its value theorem's closed application (the binder identity above). |
| RD3 | bf-778 `attempts/X86OutUpjMutF.lean`: `saltbuild EXIT=1`, exactly ONE error at **60:55** (0-based column; `hHq`). bf-779 `attempts/X86OutBjMutF.lean`: exactly ONE error at **59:55**. Each is the read-back's `put ua …` against the claimed `fu …`. |
| RD4 | 4 logs (bf-776 … bf-779); more only if RD1 is red. |

## Not in this pin
strlcpy (`strlcpy_x86j`), the D6 unescape (`unesc_x86j`) and m2 are proved in another shape: no single value rewrite, so the
generator refuses them. sum_copy's Transfer post states only that its buffer holds SOME contents. Each needs a read of its
own proof first (row 804's remainder).

## ADDENDUM 1 (2026-12-06, after bf-776 … bf-779, BEFORE bf-780): RD1 FALSE, two logs spent, the cause and the re-pin
- **Observed (scored in RESULTS, not here):** bf-776 and bf-777 each `saltbuild EXIT=1`, one error:
  `X86OutUpj.lean:43:30` / `X86OutBj.lean:42:30: Unknown identifier put`. Each theorem prints `sorryAx`.
- **The cause is the generator's, so mine:** it copied the value file's opens. X86Upj and X86Bj never open `put`, because
  their value theorems do not name it; the Transfer files open it (`open Brownfield.SU (put vT)`). A seat card on ports
  applied, and the first generator did not do it.
- **Two logs spent, also mine:** my build runner ran bf-778 and bf-779 (the reds) after both modules were red, against
  RD4's own words ("more only if RD1 is red"). Each red imports its failed module and shows that module's one error.
- **The fix:** tools/mk_x86_out_gen.py now derives the opens. Each name that a SELECTIVE open of the Transfer file brings,
  that occurs in the output contents, and that is not opened yet gets its own line, printed. It added exactly
  `open Brownfield.SU (put)` to each program. Both modules and both reds are regenerated: `git diff` shows the one open line
  and one blank line per file; line counts and the reds' sites are unchanged; binders still IDENTICAL.
- **Re-pinned, and the runner now stops at a red module:**
  - **RD1′:** bf-780 `Brownfield.S2B.X86OutUpj` and bf-781 `Brownfield.S2B.X86OutBj`: each `EXIT=0`, 0 errors in both
    orders, 0 `sorry`, standard axioms.
  - **RD3′:** only if RD1′ holds for its program: bf-782 `attempts/X86OutUpjMutF.lean` ONE error at 60:55; bf-783
    `attempts/X86OutBjMutF.lean` ONE error at 59:55.
  - **RD4** is FALSE as pinned: 8 logs, not 4.
