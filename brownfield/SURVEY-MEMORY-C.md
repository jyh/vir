# SURVEY-MEMORY-C — what the memory model for real C must express, measured first (STATUS-vir row 782; no Lean)

Written 2026-12-06 by the 184th vir head on local branch `brownfield-layer` (base 18757e3). **A survey, read before any design
or Lean; nothing here is a prediction, and no build was run.** The O111 state page names "the memory model for real C (byte
pointers, casts, allocation lifetimes)" as the largest open piece of design. This page measures what our programs and the
upstream code they came from actually use, beside what T accepts today, so the design starts from shapes, not a list of C
features.

## 1. T's memory model today (tools/llvm2s1.py at 18757e3, read from its code)
- **A pointer is (region, offset).** The regions are the pointer parameters and the array allocas of the entry block (T's
  docstring; `alloca outside the entry block` :374, `alloca of <ty>` :383).
- **One element type per region**, width and scale matching (:495).
- **A ptr slot holds one region base** (:512, :514, :518, :521; again at :799–:822 for the moving-slot form, row 531 C1).
- **A pointer is never a value:** not stored in data, not passed on (`a pointer used as a value` :597, :755); the one
  exception is the nullable slot whose load is accepted only by `ret` (the comment at :439).
- **`ptrtoint` only for a difference** of two pointers into ONE region of i8 cells (:748, :757, :761).
- **Globals are read-only constant tables** (:354).

## 2. The corpus: every tracked .ll under object*/ (tools/memory_census.py, selftest 28 needles 0 failed)
`python3 -I tools/memory_census.py .` at 18757e3 (clean): 27 functions, 4,218 instruction lines. Totals:

| shape | count | where |
|---|---|---|
| `store ptr` into DATA (not an `alloca ptr` slot) | **0** | nowhere: every one of the 179 `store ptr` is clang -O0's spill of a pointer into its own slot |
| `load ptr` from DATA | **6** | sudo `unescape` and `unescape_fixed`, 3 each (`*av`, an array of pointers) |
| struct allocas, struct GEPs | **0** | nowhere |
| `bitcast`, `inttoptr` | **0** | nowhere (opaque pointers: a cast between pointer types does not appear in this IR at all) |
| `ptrtoint` | 22 | pointer differences only (cares_encode*, strlcpy, unescape_*fixed / _m1) |
| array allocas | 3 | sum_copy.O0 and its two plants (the 16-byte local buffer, DESIGN-ALLOC) |
| `malloc` calls (the needle also reads `free`, `calloc`, `realloc`: none) | 2 | sudo `unescape`, `unescape_fixed` (one each) |
| `strlen` calls (the needle also reads `memcpy`, `memset`, `memmove`: none) | 2 | the same two |

T's verdict in the S2B pipeline's mode (`layer=True, capvar=True`, s2b_next_census.py:45): **22 ACCEPT, 5 REJECT.** Three
rejects are the -O1 plants and sum_copy.O1 (`llvm.smin`, outside the first subset; not memory). **Two are memory: sudo
`unescape` and `unescape_fixed`, `ptr slot user_args holds call2, which is not a region base`** (the malloc result).
LIMIT: these 27 are the functions T was built against, so the corpus is biased toward T's subset by construction. That is
why §3 reads the upstream code by hand.

## 3. What the extractions cut (the upstream files beside them, by line)
- **c-ares `ares_create_query`** (ares_create_query.c at cares-1_12_0, :87–:199; our extraction is the size computation of
  1.11.0's lines 101–113). The rest of the function needs:
  - **a region born mid-function with a computed size:** `buf = ares_malloc(len)` :107, with `len` from `strlen(name)` :105;
  - **its lifetime:** `free (buf)` on three error paths, :137, :150, :193;
  - **a moving write pointer into it:** `q = buf` :112, `q += HFIXEDSZ` :133, `*q++ = …` :155, :160, :170, `q += QFIXEDSZ`
    :176, and `memset(q, 0, HFIXEDSZ)` :113;
  - **header fields written as bytes:** `DNS_HEADER_SET_*` :114–:125 (byte-wise macros at fixed offsets, so i8 stores);
  - **out-parameters, a pointer written through a pointer:** `*bufp = NULL` :99 and `*bufp = buf` :199 (`*buflenp` :98, :198).
- **zlib `crc32_z`, the braided path** (crc32.c :1559; the `#ifdef W` block :1571–:1821, which our extraction drops):
  - **a pointer's address as an integer, not a difference:** `((z_size_t)buf & (W - 1))` :1586 (alignment);
  - **a byte region read as words:** `words = (z_word_t const *)buf` :1594. Under opaque pointers this is no cast at all:
    it is a wide load through a pointer that walked an i8 region, i.e. ONE region read at two widths, which :495 refuses.
- **sudo `set_cmnd`** (sudoers.c at SUDO_1_9_5p1; our `unescape.c` is this loop):
  - **an array of pointers:** `for (size = 0, av = NewArgv + 1; *av; av++) size += strlen(*av) + 1;` :958–:959;
  - **a region born mid-function:** `user_args = malloc(size)` :960;
  - **two moving pointers into two regions, one of them the new one:** `for (to = user_args, av = NewArgv + 1; (from = *av);
    av++)` :970 and `*to++ = *from++` :974.
- **strlcpy, adler32_z:** whole functions, verbatim (strlcpy.c.upstream :22–:50; adler32 minus the NO_DIVIDE branch). The
  extraction cut nothing about memory.

## 4. The gap, construct by construct
| construct | needed by | in the corpus | T today |
|---|---|---|---|
| G1 a region born by `malloc(n)`, n computed | c-ares :107, sudo :960 | sudo `unescape*` (2) | REJECT (:512: not a region base) |
| G2 its end: `free` on a path, then no use | c-ares :137/:150/:193 | **0** (the extracted loop never frees) | never exercised |
| G3 a moving pointer into a G1 region | c-ares :112–:176, sudo :974 | moving slots exist on PARAMETER regions (row 531 C1) | parameter regions only |
| G4 a pointer read from data (an array of pointers) | sudo :958, :970 | `load ptr` from data, 6 | not reached (G1 rejects first) |
| G5 a pointer written through a pointer (out-parameter) | c-ares :99, :199 | `store ptr` into data, **0** | :597 a pointer used as a value |
| G6 one region read at two widths | zlib :1594 | 0 | :495 one element type per region |
| G7 a pointer's address as an integer, beyond a difference | zlib :1586 | 0 (all 22 `ptrtoint` are differences) | :748–:761 |
| G8 `memset`/`memcpy`/`strlen` on a region | c-ares :105, :113; sudo :959 | 2 `strlen` calls, 0 `memset`/`memcpy` | outside the subset |

## 5. Options (a design sketch for row 783 to price; no figure below is a measurement)
- **A. Allocation as region birth (G1, G2, G3, G8 in part).** `malloc(n)` in a ptr slot creates a fresh region of n bytes
  (DESIGN-ALLOC's array-alloca path, generalised to a computed size anywhere in the function); `free` ends it (a later use
  faults); the pointer stays a non-value. It reaches c-ares' body except the out-parameter, and sudo's copy loop except `*av`.
  The VIR already carries `alloc`/`free` (DESIGN-ALLOC §2: Sim2 and S2 have one each). Smallest of the three.
- **B. Pointers as values (G4, G5).** A pointer is a first-class (region id, offset) value that can be stored in data,
  loaded and returned; a store of regions keyed by id, and a liveness bit per region. It reaches sudo's `*av` and c-ares' out-
  parameters; a narrow first form for G5 alone reads the out-parameter as the function's result (c-ares writes `*bufp` once
  on success, :199).
- **C. Byte-addressed regions (G6, G7).** Every region is bytes; a wide load or store composes or splits little-endian
  bytes; alignment is a fact about the region's base. It reaches zlib's braided path. Largest: every existing load/store
  lemma family gains a byte-composition layer.

**Recommendation (a branch, reversible):** A first, with B's narrow out-parameter form, aimed at ONE real function: the whole
of c-ares `ares_create_query` at 1.12.0, CVE-2016-5180's function, whose size computation is already through x86 (rows
708–739) so the oracle and the version theorems have a place to land. sudo's `set_cmnd` loop then needs B proper (G4); zlib's
braided path needs C. **Row 783 prices A + B-narrow on `ares_create_query`** (T's rules, the VIR ops it emits, the L2 and S2
lemmas that move) before any prediction.

## What would show this page wrong
- A `store ptr` into data in any tracked .ll: the census reads 0, from the slot split, which its selftest plants both ways.
- A memory construct in sudo's, c-ares' or zlib's cut code that §3 does not list: §3 is a reading by hand of the named line
  ranges, not a parse; a construct outside them is not claimed absent.
- T accepting `unescape.O0.ll` in some mode: §2 reads two modes only (layer+capvar, and T's bare default), not row 733's
  hardened flags.
