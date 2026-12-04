# SURVEY-S2B-SEVENTH: the seventh program, a SECOND real CVE with its shipped fix (STATUS-vir row 706; no Lean)

Written 2026-12-04 by the 163rd vir head on local branch `brownfield-layer`, after row 704 proved item 5 for sudo.

## Why a seventh, and what it must add
- Paper's four candidates are all through the x86 edge (adler32_z, strlcpy, sudo D6 + m2, crc32_z), and so is sum_copy.
- Row 704 proved the fix packet's item 5 for ONE real bug. The next program should be a SECOND real CVE with the fix its maintainers
  shipped, so the whole packet runs again on code nobody planted.
- Its licence must let it sit in a public repository.
- It should add a SHAPE that the six programs lack, not a seventh near-copy (SURVEY-S2B-FIFTH Addendum 2).
- Its stage 3, when it reaches the x86 edge, is pinned before any Lean under vstepRSN. That is row 614's re-read condition: a fresh
  set of declarations, red and green, for the declaration planner.

## Candidates
| # | candidate | read? | what it adds |
|---|---|---|---|
| 1 | **c-ares `ares_create_query`, CVE-2016-5180** ("avoid single-byte buffer overwrite … when the name ends with an escaped dot"). Fix commit 65c71be1cbe5 (2016-09-29). Vulnerable: tag cares-1_11_0, `ares_create_query.c` blob a34dda7de6de6d3280d7ec5c952fd72b32e96fe2. Fixed: tag cares-1_12_0, blob 7f4c52d41dfbf45f80addd9611c8665f7e543b73. Both are `git hash-object`-verified against the forge's own sha. Licence MIT (the forge's SPDX; M.I.T.'s permission notice in the file, lines 2–15; corrected from "2–8", which were grep hits inside it). | **READ at the forge, both blobs and the fix's whole patch** | **A SIZING bug:** the buffer's size comes from a COUNTING loop that disagrees with the WRITING loop on one input class. Every bug so far was a loop's own bound (sudo's skip, the plants' `<=` and clamp). Escapes, as in sudo's case, plus nested label loops and three moving pointers. |
| 2 | musl `inet_pton`, CVE-2015-1817 | NOT read; from knowledge only | a parser writing a fixed 16-byte result |
| 3 | musl `__dn_expand`, CVE-2014-3484 | NOT read; from knowledge only | a DNS name decompressor with jumps |

Candidates 2 and 3 are named from knowledge. Their locators are unverified: musl's canonical repository is not on GitHub. If either
is chosen, paper is asked for a locator check first, as for its own survey.

## Candidate 1, read
- **The vulnerable sizing (cares-1_11_0, :98–110).** `len = 1`. Then a loop over name counts one byte per character, where `\x`
  (with x not NUL) counts once. Then it adds 1 unless the name is empty or its last CHARACTER is `.`. That last test reads the
  text, not the escape scan, so for a name ending in `\.` it skips the final label's length byte. The buffer is then
  `len + HFIXEDSZ + QFIXEDSZ (+ EDNSFIXEDSZ)` bytes from `ares_malloc`.
- **The writer (:150–177).** For each label it counts the label (same escape rule), writes the length byte, then copies with
  the same rule, then writes the zero label. For `a\.` the writer emits [2, 'a', '.', 0], 4 bytes. The count gave 3. **One byte
  over.**
- **The fix (cares-1_12_0).** The buffer becomes `strlen(name) + 2 + HFIXEDSZ + QFIXEDSZ (+ EDNS)`, an upper bound. The writer is
  unchanged. The returned length becomes the bytes actually written (`q - buf`). The 255-byte check moves after encoding, on that
  length. Every early return now frees the buffer.
- **Item 5's shape here.** Off the bug, the count should equal the written length, so both versions should return the same buffer
  bytes and the same length. On the bug, the fix turns a one-byte heap overwrite into a value. Whether the fix also changes values
  off a fault, as sudo's did (row 704, B), is a CENSUS question, measured before any Lean, never assumed.

## The narrowing (an intake row decides it with T; written here as the plan)
- **D1:** the DNS header, question and EDNS stores are dropped, with `memset`. They write constants at fixed offsets and touch no
  name byte.
- **D2:** `ares_malloc` is replaced by a caller region, and the version's OWN size expression becomes the theorem's sizing
  hypothesis: the count for p1, `strlen + 2` for p2. This is m2's form (the caller's sizing as a hypothesis), and the bug
  survives it.
- **D3:** the count and the writer are TWO functions, one T object each: a read-only count with a value, and the writer over a
  region. Composed, the sizing hypothesis is the count's value.
- **D4:** the `strcmp(name, ".")` special case is kept if T accepts a constant-string compare as a two-byte test, and dropped as
  a stated deviation otherwise.

## The price (counted logs, s2b_stage_census over bf-196..352; sudo's rows as the template)
- Intake and T's acceptance: no Lean, a census on two axes as in row 704 step 1.
- L2 safety, refutation and value for p2, plus the refutation for p1: sudo D6 took bf-167..177, 11 logs (rows 548 and 552).
  The count function is extra. **12–18 logs.**
- Item 5 at L2: row 704's 3 logs. Through the x86 edge: D6's 10 logs, and m2's 14 as the upper end.
- **Recommendation: candidate 1, c-ares.** It is a real CVE with a shipped fix and a new bug shape (sizing, not bounds) under
  MIT. Its first act is an INTAKE row: both narrowed objects extracted by script from the two verified blobs; clang -O0 IR by
  object-SUDO/CMD.txt's recipe; T in its modes; a native census of the bug class before any prediction about Lean.

**What would show this file wrong:** a blob sha that the forge does not return for those tags and that path, or a reading of
:98–110 or :150–177 that the fetched files do not show.
