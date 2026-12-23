# STATUS-vir row 542: T learns the narrowed sudo object's three refusals (G6a, G7, G8) — predictions, pinned BEFORE any change

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`, after RESULTS-SUDO-INTAKE (f89c88d).
**When this file is committed:** T is at 17d563d's bytes; no fixture of this row exists; no tool of this row exists. The writer is
also the builder. No Lean in this row. The triples are row 543, priced first.

## The design, fixed here
- **G6a: a pointer difference no longer depends on block order.**
  - Today, C5's i8 test reads the region's element type at the difference itself, and that type is fixed at the region's first
    access in PROGRAM order.
  - Now, when the type is still unknown at the difference, the test is DEFERRED to the end of translation, after every block is
    built. It then refuses with the same message, naming the region's final type (or None if the region is never accessed).
  - A type already known at the difference is tested there, as today. The term T emits does not change: the test emits no code.
- **G7: a returned pointer.** `ret ptr %x`, where %x is (region r, offset o), returns `pair (bool true) o`.
  - The region is static: it is the slot's one region. It is named in a new info key, `ret_region`, which is present only when a
    pointer is returned, so every other info dict is unchanged.
- **G8: a NULLABLE pointer slot.** A ptr slot that receives `store ptr null` is NULLABLE.
  - It gets one bool state component, its null flag. The flag is last in the layout, after the phis, so a file with no such
    slot has an unchanged layout.
  - `store ptr null` sets the flag true and leaves the offset alone. Any other store into the slot sets the flag false, and
    otherwise does what it does today (C1/C4 and the movechk probe).
  - A load from a nullable slot is a NULLABLE pointer (region, offset, flag). **Its only accepted use is `ret ptr`**, which
    becomes `ite flag (ret (pair (bool false) (int 0))) (ret (pair (bool true) o))`.
  - Every other use is refused by T's existing checks: a load or store through it, a gep, a ptrtoint, a null compare, a store
    into another slot, or any use as a value.
  - So NULL is never dereferenced in the term, and C2's "a region pointer is never null" stays true of every pointer T lets
    you access.
- Each of the three is guarded so that ONE line, undone, removes it. Those lines are the mutants of TS6, written as `sed` lines
  committed before their runs.

## Fixtures (probes/sudo/, clang -O0 by the object's O0 command; each over a 16-cell i8 region whose cell j holds (37 j + 11) mod 256)
- `g6a_diff(p, n)`: `q = p; while (n > 0) { if (q - p > 4) return -1; *q++ = 7; n--; } return q - p;`. The difference comes before
  the region's first access in program order. C gives n for 0 ≤ n ≤ 5 and −1 for n ≥ 6, with cells 0 … min(n, 5) − 1 set to 7.
- `g6a_wide(p, n)`: `q = p; if (q - p > n) return -1; *(int32_t *)q = 5; return 0;`. The region's only access is an i32 store, after
  the difference. **It must stay refused**, now for `i32`.
- `g7_ret(p, n)`: `q = p; while (n > 0) { q++; n--; } return q;`. C gives p + n, read as `pair (bool true) n`.
- `g8_null(p, n)`: `q = p; if (n > 5) return NULL; while (n > 0) { q++; n--; } return q;`. C gives NULL for n > 5, read as
  `pair (bool false) 0`, and p + n otherwise.
- `g8_deref(p, n)`: `q = p; if (n > 5) q = NULL; return *q;`. A nullable pointer dereferenced. **It must stay refused**, now as
  `load through a non-pointer`.
- The checker `tools/check_t_sudo.py` takes a T path and runs each fixture in all 16 runs (8 modes × movechk off/on). It runs
  T's reference interpreter on n ∈ {0, 3, 5, 6, 9, 16}. It computes C's value from the inputs by the C source's arithmetic:
  never typed per input, never read from a run.

## The predictions
| id | prediction |
|---|---|
| TS1 | **RED FIRST, at T = 17d563d's bytes:** all five fixtures are REJECTED in all 16 runs. g6a_diff and g6a_wide: `pointer difference on a region of None`. g7_ret: `a pointer used as a value`. g8_null and g8_deref: `operand 'null'`. |
| TS2 | **The change is ≤ 60 added lines in tools/llvm2s1.py** (`git diff --numstat`), and `llvm2s1.py --selftest` still passes. |
| TS3 | **GREEN, after the change:** check_t_sudo reports 0 DIFFER. g6a_diff, g7_ret and g8_null are ACCEPTED in all 16 runs, and the interpreter's result equals C's on every input, cells included for g6a_diff. g6a_wide is refused for `i32` in all 16 runs. g8_deref is refused with `load through a non-pointer` in all 16 runs. |
| TS4 | **No earlier term changes.** diff_t_versions gains a `--wide` population: object/, every probe directory except probes/sudo, object-ADLER and object-STRLCPY, in all 16 runs (movechk added). Under `--wide`, T at 17d563d and the new T differ on **0** runs. The tool's default population and behaviour are unchanged. A `--plant` of object-SUDO/unescape_one.O0.ll DIFFERS (refused, then accepted), so the comparison can fail. |
| TS5 | **SI3's tail (PREDICTIONS-SUDO-INTAKE), scored:** p1 and m2 are ACCEPTED in all 16 runs. p2 and m1 are ACCEPTED in the 8 layer runs. In the 8 non-layer runs they are REJECTED with `sub without nsw/nuw (wrapping needs a mod L1 lacks): %sub = sub i64 %14, %sub.ptr.sub`. |
| TS6 | **Each change is needed (red backwards).** Three mutants, each the new T with ONE guard line undone, re-run on the fixtures and the four sudo files. M-G6a: g6a_diff, g6a_wide, p2 and m1 refused for `region of None` (all 16 runs; the difference precedes the wrapping sub in if.end). M-G7: g7_ret, g8_null, p1 and m2 refused with `a pointer used as a value` (all 16); p2 and m1 refused that way in the 8 layer runs. M-G8: g8_null and g8_deref refused with `operand 'null'` (all 16); p2 and m1 refused that way in the 8 layer runs. In the non-layer runs of M-G7 and M-G8, p2 and m1 refuse earlier, at the wrapping sub, as in TS5. In each mutant, every fixture the mutant does not touch scores as in TS3. |
| TS7 | **The term agrees with the native ASan matrix** (RESULTS-SUDO-INTAKE SI4) on all 16 cells, in `--layer --no-default` with movechk off and on (32 runs). T's interpreter runs with from at cap 0 (Lf cells) and user_args at cap 100 (Lu cells). **Faults:** every ASan READ cell is a `load index fault` on from at i = 2. Every ASan WRITE cell at user_args + k is a `store index fault` on user_args at i = k with movechk off. With movechk on, it is a `load index fault` at the same i: to's probe of its move to k + 1 stops the run one instruction before the write. **Clean cells:** every clean cell returns `pair (bool true) 0` with user_args's cells equal to ASan's bytes, or `pair (bool false) 0` where ASan's run returned NULL. A tool `tools/sudo_term_witness.py` computes this. It reads the expected cells from object-SUDO/ASAN-sudo.out, never from a typed table. |

**What would show the design wrong:** an earlier term that changes (TS4); a nullable pointer accepted anywhere but a `ret` (g8_deref
accepted); a fixture's value that differs from C's; a term outcome that disagrees with native on any cell (TS7).
