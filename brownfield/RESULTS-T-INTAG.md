# RESULTS — STATUS-vir row 816: T's `--in-tag K` and sudo's W twin (PREDICTIONS-T-INTAG, pinned at a5792607)

Scored 2026-12-06 by the 195th vir head on local branch `brownfield-layer`. Python only, 0 logs. **7 of 7 HOLD.**
Every statement here about sudo's `set_cmnd` carries the helm's condition (@130,049,419): **under `--in-tag` the caller's pointer
array holds Int TAGS, not addresses (at x86 too), so the program T reads is not byte-for-byte sudo's caller.**

| id | verdict | measured |
|---|---|---|
| IT1 | **HOLDS** | A31 written first and run on the unchanged rule: `1 arms failed`, the one line `A31 raised TypeError("translate() got an unexpected keyword argument 'intag'")` (the arm's two old-reason checks passed on that T). After the rule: `llvm2s1 selftest: 0 arms failed`, rc 0. |
| IT2 | **HOLDS** | A31 green in the four modes. Read beside the green, not from it (scratch peek, the hardened chain mode): all 19 rows of probes/intag/it.native.txt agree: the 11 native numbers equal (5, 3, 0, 4, 8, 3; 97, 98, 0, −61, 0), the 5 ASan rows (3 heap-buffer-overflow in walk/index, 1 underflow, 1 SEGV on a NULL) each `load index fault`, and the 3 T-ONLY rows (a tag past 2) fault at (s1, −1). `info['intag']` = `{'k': 2, 'slots': ['from'], 'cells': ['av']}` (it_index: slots `[]`); the Lean header's IN-TAG line states the deviation; under capvar Γ₀ = [CAP_s2, CAP_s1, CAP_av]. |
| IT3 | **HOLDS** | tools/t_intag_mutants.py: M0 (the identity, the mirror's own control) rc 0, 0 failing; **M1** (else reads (s1, o)) 16 failing checks, **M2** (tag j reads s_(K+1−j)) 36, **M3** (null test inverted) 40, **M4** (a tagged slot's store keeps its tag) 20; each red at **A31 only**. |
| IT4 | **HOLDS** | tools/t_unchanged.py T@9bd18f58 vs the new T: `files 83, runs 5312 (old: 3040 accepted, 2272 rejected), differ 0`, rc 0. Control `--new-kw intag=True`: `differ 3168`, rc 1 (K string caps join every state, so every accepted term moves under the flag). |
| IT5 | **HOLDS** | `extract.py … --w`: unescape_w.c and unescape_fixed_w.c written, each anchor read once; the six earlier outputs byte-unchanged (`git status`: none modified); each twin differs from its verbatim file in exactly the three declared lines (the header, D4, D7); both compile (0 home paths in the .ll). |
| IT6 | **HOLDS** | tools/t_where_w.py (kept as object-SUDO/T816-w-verdict.out): **16 of 16 REJECTED at the return block's `ret ptr`** (`ret ptr %43`, unescape_fixed_w.O0.ll:221; `ret ptr %35`, unescape_w.O0.ll:183), "a pointer used as a value", in every subset of the hardened three. Blocks are translated in program order and `return` is last, so every earlier block, including D7's loop, the tag walk, D4's phi and both room checks, was taken. |
| IT7 | **HOLDS** | 0 logs. Files that existed at the pin and changed: tools/llvm2s1.py, object-SUDO/extract.py, object-SUDO/CMD.txt and probes/intag/CMD.txt (notes). New: the two W twins and their .ll, T816-w-verdict.out, the oracle (it_native.c, cases.txt, run_native.py, it.native.txt), tools/t_where_w.py, tools/t_intag_mutants.py. The price page carries a LATER line (desk ADZ), a record, not code. |

## What this changes
- **The price page under-read the function.** Its WRONG IF fires: T's next refusal after `--in-tag` is neither `isspace` nor
  `strlen(*av)` (both are W-twin source forms now) but the RETURN: `set_cmnd` returns `user_args`, a heap pointer, or NULL, and
  G7 (llvm2s1.py, the `ret` handler) takes a returned pointer into a PARAMETER region only. PRICE-SUDO-SETCMND-B ADDENDUM 1.
- **The next rule (row 817):** a returned pointer into a heap-cap region the function never frees, in G7's own form (`pair
  (bool true) o`, NULL `pair (bool false) 0` through the nullable retval slot), opt-in, red first. Never-freed is the soundness
  condition: `--heap-cap` drops `free`, so a returned pointer after a free would dangle unseen; T refuses that case statically.
- `--in-tag` itself is reusable: any function that walks a NULL-terminated array of caller strings.

## Limits (beside the verdicts)
- The native oracle has no row for a tag past K: T's world holds exactly K strings, and those rows are T's design, not C's.
- A31 drives K = 2 only, the fixtures' and the price's K. A tagged pointer is READ ONLY (a store through it is refused), cannot
  be copied to another slot, returned, or GEP'd twice: sudo's function needs none of these.
- `(s1, −1)` is both the dispatch's fault and a real underflow of s1 (A31's `index −1` row): the two faults print alike.

## Addendum 1 (2026-12-08, the 262nd vir head, row 944): IT3's command, re-run at d6575d1d
A non-author read (evidence's O111 rank 5, at 1bdd0360) found IT3's command exiting rc 1: `tools/t_intag_mutants.py` printed M0
to M2 and then refused its own M3 (*"M3: the old text occurs 2 times"*), so M4 never ran. The cause is row 836 (98272681,
`--ptr-eq`), which added a second copy of M3's anchor text to T. The in-tag site is the copy in `return go(…)` (tools/llvm2s1.py
L998 at d6575d1d), and `--ptr-eq`'s is in `rest = go(…)` (L1031). The harness's M3 anchor is now the in-tag line's own text,
which occurs once. **Red first:** at d6575d1d the harness as committed exits rc 1 at M3. With the anchor fixed it exits rc 0:
M0 0 failing, and M1 16 · M2 36 · M3 40 · M4 20, each red at **A31 only**, which are the numbers above. IT3 still HOLDS. The
verdicts above are not edited.
