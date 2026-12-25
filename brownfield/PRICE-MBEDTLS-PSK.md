# PRICE-MBEDTLS-PSK (STATUS-vir row 889; no Lean, no T code): the memory model's narrowest next step, priced on mbedTLS

**Object:** `ssl_parse_server_psk_hint`, mbedTLS 2.7.0 (CVE-2018-9989, VULNERABLE) and 2.7.2 (FIXED), the kit's extracts
(object-NEXT887/obj/mbedtls_psk_hint_v27{0,2}.c; CMD.txt names each upstream blob). The r887 page's rank 3. It feeds the 12-14
review's open item, "the memory model for real C". **Measured** at pin 07bc8f86 (PREDICTIONS-MBEDTLS-PSK); the kit is
object-NEXT887/price889/ (`bash object-NEXT887/price889/run_889.sh` from brownfield/), T = tools/llvm2s1.py, sha256/16
2733de6f8015a0d3 (the r887 page's T, unchanged).

## The predictions, scored (each from run_889.sh's own outputs)
| id | outcome | verdict |
|---|---|---|
| MP1 | standin.out: 4 files, every substitution matched its count; rc 0 | HOLDS |
| MP2 | build.out: 4 × `clang rc=0`, `defines=1` | HOLDS |
| MP3 | control_889.py: both originals' reach blocks EQUAL reach-candidates.out's (340 B and 300 B); rc 0 | HOLDS |
| MP4 | v270__S1 and v272__S1: 0 of 111 each (D16 0/16, REC 0/37, WIDE 0/58); no :1189 or :985 line | HOLDS |
| MP5 | v270__S2 and v272__S2: ACCEPTED in 31 of 54 each (D16 8/16, REC 13/18, WIDE 10/20) | HOLDS |

## What the function does with memory (read from the IR, object-NEXT887/obj/mbedtls_psk_hint_v270.O0.ll)
`p` is an **in/out cursor**: `load ptr, ptr %p` reads a pointer from the caller's cell (G4), the function reads two bytes at
it (`(*p)[0]`, `(*p)[1]`), and `store ptr %add.ptr, ptr %7` writes the advanced pointer back through `p` (G5), twice. `end`
points into the SAME buffer, and no parameter names that buffer. The bound check is `icmp ugt ptr` of two pointers into it.
`ssl` is only cast to void. 2.7.0's bug: the two reads come BEFORE any check that two bytes remain, so with `end - *p < 2`
they read past `end`. 2.7.2 adds `if (*p > end - 2)` first and writes the length check as `*p > end - len`.

## What T must accept: two rules, both opt-in (every other output unchanged, as rows 786–837)
- **R1 CURSOR (B at its narrowest, G4 + G5 for one cursor):** `--cursor P:Q,…`. P's cell holds a pointer into a caller
  region M that no parameter names; M enters as a region of its own (length R_M), the cursor as an Int state component `c`
  (initial ARG_c), each Q as (M, ARG_Q) by B1's form. `load ptr` through P gives (M, c); `store ptr (M, o)` through P sets
  c := o; a store through P of a pointer into any other region is refused (the general G5 stays out). `c`'s final value is
  an OUTPUT of the function, as out-tag's cell is (row 787). The contract 0 ≤ ARG_c, ARG_Q ≤ R_M is ASSUMED and named in
  the Lean header, as B1's is.
- **R2 POINTER ORDER (B2's sibling):** `icmp ult|ugt|ule|uge ptr` of two pointers in ONE region is the order of their
  offsets; across two regions, refused. It is B2's code (llvm2s1.py:999–1010) with `lt`/`le` for `eq`, and it inherits B2's
  `fprobe` (row 737): under movechk_formed, a pointer formed past the region and escaping into the compare is probed at its
  formation, so 2.7.0's `*p + len` and 2.7.2's `end - len` need no new rule for out-of-range formation.

## The S1 shape it would emit (measured, not sketched)
The S2 stand-in IS that shape written in C: the cursor as an index cell (`long *pi`), the buffer as a region (`buf`), `end`
as an offset (`long endi`). T accepts it TODAY in 31 of 54 modes for both versions, so R1 + R2 emit only VIR ops T already
emits: no new op, and no new L2 or S2 lemma for the term. In layer mode T reports regions `ssl`, `buf`, `pi` and promoted
slots `retval`, `ssl.addr`, `buf.addr`, `pi.addr`, `endi.addr`, `ret`, `len` (llvm2s1.py's ACCEPTED line for v270__S2).
What is new is the STATEMENT: the post names c' (the cursor's final offset), as out-tag's statements name the written cell.

## Which existing rules it touches
B1 one-region (row 836): R1 generalises the base from a pointer parameter to the cursor's region. B2 ptr-eq (row 836): R2
is its order form. Row 531 C1 (moving slots): `c` is a moving offset held in the caller's cell instead of a local slot.
Out-tag (row 787): one of 2.7.0's 54 refusals is out-tag's (`only null or a heap-cap base is written through a pointer
parameter`, the REC mode with unesc_w_fixed_j's flags); R1 is the cursor case it refuses. In-tag (row 816) is NOT used: a tag names a region and drops the offset, and a
cursor needs the offset. Gep-chain (row 788): 2.7.0's `buf + *pi + len` is a GEP of a GEP in S1 (14 refusals without
`--gep-chain`); under R1 the second GEP is one index from (M, c), a moving pointer's GEP.

## The first refusal after each rule (measured: site_889.py, site.out)
- After R1 (S1): **R2's compare.** site_889.py ran four modes on each S1. In the WIDE mode, with and without
  `--one-region buf:end`, both versions refuse at `%cmp = icmp ugt ptr` ("a pointer used as a value", llvm2s1.py:748). In
  the two D16 layer modes, v272 also refuses at the compare, and v270 refuses first at `buf + *pi + len`, a GEP of a GEP
  (no `--gep-chain` there). Over all 111 modes, reach counts 53 / 60 refusals at :748 (v270 / v272), 14 / 0 at the GEP of a
  GEP, 8 / 0 at `shl` and 36 / 51 at GEP scale.
- After R1 + R2 (S2): **nothing in this function.** 23 of 54 modes still refuse, for two reasons the price does not carry.
  modes_889.py (modes.out) reads each mode one by one, in both versions. The 8 D16 modes with `layer=0` refuse `shl`
  ("outside the first subset"); the 8 with `layer=1` accept. In WIDE, exactly 5 one-region specs refuse GEP scale, ×2
  framecap = 10: 'ssl:buf,pi', 'buf:pi', 'buf:ssl,pi', 'pi:buf', 'pi:ssl,buf', the specs that put `buf` and `pi` in one
  region. Every other spec accepts. REC's 5 GEP-scale refusals are the same 5 specs under its one one-region key (by
  reach's construction, not re-run here): 8 + 10 + 5 = 23. Such a spec aims `pi`'s i64 cell into `buf`'s i8 region, which
  R1 would never write.

## A limit the price must carry into any theorem
The bug reads past `end`, a LOGICAL bound. In mbedTLS's caller `end` is `ssl->in_msg + ssl->in_hslen`
(upstream/ssl_cli.c.mbedtls-2.7.0:2344), the handshake message's length. Whether the input buffer also ends there is the
caller's allocation, which this page did not read. Where it does not, a 1–2 byte read past `end` is not past M, and
neither ASan nor T's region fault sees it. An item-5-shaped theorem therefore states one of two things, and that choice belongs to whoever
commissions the intake: R_M = ARG_end (an exact-size message, the case where the bug is a fault), or a read-set property
(every read lies in [ARG_c, ARG_end)), which needs no fault at all.

## The price (by precedent; nothing below is a measurement)
R2: one `elif` beside B2 and one selftest arm, red first, of B2's size (row 836 added three rules, +181/−13 lines). R1: of
in-tag's and out-tag's order (rows 816 and 787: +203/−13 and +55/−4), with an arm red first and t_unchanged's flag-off
control. Then a differential in row 888's form against native ASan on an exact-size message. No Lean before the intake is
commissioned: **a new program is an intention, and the choice is his.**

## What would show this page wrong
A re-run of run_889.sh at 07bc8f86 printing a different verdict; T's compare refusal in S1 coming from any instruction but
the `icmp u… ptr` (site.out names it); an S2-accepted mode whose term uses an op the layer subset lacks; or mbedTLS's caller
passing an `end` equal to its buffer's end (then the limit above is moot).
