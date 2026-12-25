# PRICE-CARES-WHOLE — SURVEY-MEMORY-C's option A + B-narrow on the whole of c-ares `ares_create_query` 1.12.0 (STATUS-vir row 783)

Written 2026-12-06 by the 184th vir head on local branch `brownfield-layer`. **A price, read before any prediction or Lean; no
build was run.** Step 1 is measured (b039228); every figure in §3 that is not a count of T rules is an ESTIMATE, marked so.

## 1. The object (step 1, measured at b039228)
- `object-CARES/cares_create_query_whole.c`, by `extract_cares_whole.py` (CMD.txt): the WHOLE function, verbatim from the
  1.12.0 blob 7f4c52d4, with verbatim definitions from four c-ares headers at the same tag; deviations W1 (`ares_malloc` is
  `malloc`) and W2 (libc headers for ares_setup.h's chain). clang -O0 by CMD.txt's line: rc 0, 0 diagnostics, one function,
  354 instruction lines.
- **T rejects it in all 16 modes** (T-cares_create_query_whole.out) at its FIRST memory construct: `ptr slot buf holds call4,
  which is not a region base`, the `malloc` (G1). Every later construct is unread by T until G1 passes.
- memory_census counts on it: G1 1 `malloc` (in the entry block); G2 3 `free`; G5 2 `store ptr` into data (`*bufp = NULL`,
  `*bufp = buf`; `*buflenp` is an i32 store, already in the subset); G8 1 `strlen`, 2 memsets, 1 `strcmp`; 31 i8 GEPs; 2
  `ptrtoint`, both `buflen = q - buf`, a difference within one i8 region, which T already admits (:757, :761); 0 pointer loads
  from data; 0 structs.
- **Fortification:** Apple's <string.h> turns each `memset` into `__memset_chk` with an `llvm.objectsize`, even at -O0. Compiled
  with `-D_FORTIFY_SOURCE=0` (a probe, not committed), both are plain `llvm.memset.p0.i64` with constant lengths (12 and 11).

## 2. What each construct needs, and what already exists
| | construct | route | what exists | new |
|---|---|---|---|---|
| G1 | `buf = malloc(len)`, len from `strlen(name)` | **H, the heap as a caller region** (the frame route's twin): T `--heap-cap` makes the malloc result a Γ₀ cap `CAP_buf` the caller provides, of `len` cells; `if (!buf)` reads false | `--frame-cap` (row 593) does exactly this for an entry-block array; the x86 chain takes such a term UNCHANGED (DESIGN-ALLOC §3 B: TypedS, SrcRS/SrcRN, G) | the rule for a `malloc` call in the entry block; a size precondition that depends on the input (as src's does) |
| | | A, the bump allocator (DESIGN-ALLOC §3 A) | priced, unbuilt | DESIGN-ALLOC's floor of 35–90 builds is for a CONSTANT size; a computed size adds to it |
| G2 | `free (buf)` on three error paths | under H, dropped, as the frame route drops its free | row 593's rule | nothing; G2's "no use after free" is then NOT proved (a limit) |
| G3 | `q = buf; *q++ = …; q += …` | T's moving-slot rule (row 531 C1) on `CAP_buf`, a Γ₀ cap like a parameter's | the rule, for parameter regions | none expected; read by one T run once H passes |
| G5 | `*bufp = NULL; … *bufp = buf` | B-narrow: `bufp` is a one-cell region whose cell T writes as a TAG (0 for null, 1 for `CAP_buf`); the postcondition reads the tag | `*buflenp` (i32 into a region) is in the subset | a T rule for a `store ptr` of null or of a heap-cap base into a ptr-typed out-parameter; the statement shape |
| G8 | `memset(q, 0, 12)`, `memset(q, 0, 11)` | W3 `-D_FORTIFY_SOURCE=0`, then `llvm.memset` with a constant length becomes that many i8 stores of 0 | i8 stores at an offset | a T rule (unrolled stores), red first |
| G8 | `strlen(name)` | a T rule emitting the loop as dispatcher blocks (T has no calls) | loops over an i8 region (strlcpy's) | the rule |
| G8 | `strcmp(name, ".") == 0` against `@.str` | a T rule for `strcmp` against a constant global, used only as `== 0`: two byte compares | read-only global tables (:354) | the rule |

**Why W3 is honest (an argument, not a measurement):** the fortified `__memset_chk` aborts only when its length exceeds
`llvm.objectsize`'s answer; for a `malloc` result of unknown size at -O0 that answer is "unknown" (all ones), so the check
cannot fire. W3 removes a check that cannot fire; it is a build flag, recorded in CMD.txt, never a source edit. A run of the
fortified and W3 binaries on the oracle's names would turn the argument into a measurement (step 2b below).

## 3. The price, in order (a branch: internal and reversible)
**ORDER CORRECTED (the same head, before any step was taken): H comes FIRST.** T stops at its first reject, and the malloc
(G1) is first, so the G8 rules could only be tried on planted text until H passes; with H first, T's next reject on the real
object names the next rule to write. Read the steps below in the order 2, 1, 3, 4 (step 2b goes with step 1, beside W3).
1. **W3 + the three G8 rules** (Python, red first, a selftest arm each, no build): memset unrolled, strlen's loop, strcmp's
   idiom. Acceptance: T's interpreter computes the native extract's bytes on the cares_xm_native names.
2. **H: T `--heap-cap`** (Python, red first): arm "the whole function's heap-cap term has 0 alloc and 0 free, Γ₀ carries
   CAP_buf"; a mutant that keeps the malloc reds it; the default and `--frame-cap` outputs byte-unchanged on all 28 files.
   2b. the fortified and W3 binaries agree on the oracle's names (no Lean).
3. **B-narrow's tag rule for `*bufp`** (Python, red first).
4. **T accepts the whole function in layer mode.** Only then is the Lean chain priced, MEASURED from the term by
   tools/weighted_planner.py (the stage-3 cost model, a seat card), not estimated here.
   ESTIMATE, for scale only: the chain's five stages at the frame route's 10–17 builds per program (DESIGN-ALLOC §3 B) is a
   floor; the term is 354 IR lines against sum_copy's 48, so the true figure is likely several times that.
5. Optional, after: route A (malloc inside the model) or B proper (pointers as values with a liveness bit), which would prove
   what H assumes: the region is fresh, and nothing uses it after `free`.

**What H's result would NOT claim, to be stated wherever it is cited:** the allocator is trusted to return a fresh, disjoint
region of `len` bytes; the ENOMEM path (`malloc` returns NULL) is outside the contract; use-after-free is not checked (the
frees are dropped); `strlen`'s and `strcmp`'s semantics are T's rules, trusted as T is.

## What would show this price wrong
- T, past G1 under H, rejecting at a construct §2 does not list: §2 is read from the census and the source, not from a T run
  past the malloc (none is possible yet).
- `llvm.objectsize` answering a finite size for the malloc result at -O0 (then the fortified check can fire, and W3 changes
  behaviour): step 2b measures it.
- The Lean chain needing a compiler or IR copy for H (the frame route needed none, DESIGN-ALLOC §3 B): read at step 4.
