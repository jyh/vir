# SURVEY-S2B-EIGHTH: the eighth program, after sudo set_cmnd (STATUS-vir row 833; no Lean)

Written 2026-12-06 by the 204th vir head on local branch `brownfield-layer`, after row 831 closed PRICE-SUDO-SETCMND-B's route
(steps 1–5, rows 816–831). The objects read are in object-MUSL/ (CMD.txt says how each was fetched, verified and run).

## Why an eighth, and what it must add
- **Paper's four candidates are all taken:** adler32_z (SURVEY-ADLER), strlcpy (SURVEY-STRLCPY), sudo's unescape loop (SURVEY-SUDO,
  its route ending at row 831) and crc32_z (row 553, object-CRC32). SURVEY-S2B-SEVENTH's other two candidates, both musl CVEs,
  were named from knowledge with their locators unverified. Both are read here.
- **The O111 state page's open list** (the campaign's state record of 2026-12-05, its "Open" section) names the memory model for real C (byte
  pointers, casts, allocation lifetimes) as the largest open piece. A candidate that meets one of those at a small size is worth
  more than another loop over one region.
- As before: a real CVE with the fix its maintainers shipped, a licence that lets it sit in a public repository, and a shape the
  seven programs lack.

## Candidates (both READ at musl's git host; blobs verified by `git hash-object`; CVE records read at NVD)
| # | candidate | what it adds | T today (tools/llvm2s1.py at a60d55d0, 16 default modes) |
|---|---|---|---|
| 1 | **musl `__dn_expand`, CVE-2014-3484.** Vulnerable v1.1.1, src/network/dn_expand.c blob 96adf37e4a9f (29 lines); fixed by b3d9e0b94ea7 (2014-06-05), v1.1.2 blob 849df19a13cf (31 lines). NVD: "Multiple stack-based buffer overflows … via an invalid name length in a DNS response or … denial of service … related to an infinite loop with no output"; its references name b3d9e0b94ea7. | **Three pointers into ONE buffer** (`base`, `end`, `src` into the DNS message) and a pointer computed from the DATA (`p = base + j`, j from two message bytes): pointer provenance, the memory model's first item, at 29 lines. **Two bugs:** a space check that never shrinks (an overflow by many bytes, not one), and a hang on a compression-pointer cycle (the first LIVENESS bug in the campaign). | **0 of 16:** "ptr slot p holds two regions", raised at llvm2s1.py:583 (measured by a trace hook, object-MUSL/t_site.out): T gives each pointer slot ONE region for the whole function, and `p` holds `src`'s region and then `base`'s. The refusal IS the open item. |
| 2 | **musl `inet_pton`, CVE-2015-1817.** Vulnerable v1.1.7, src/network/inet_pton.c blob 4496b47b6d6c (70 lines); fixed by fc13acc3dcb5 (2015-03-23), v1.1.8 blob d36c368917da (71 lines). NVD: "Stack-based buffer overflow in the inet_pton function … 1.1.0 through 1.1.7". | A LOCAL array of `uint16_t` (two-byte elements) written out as bytes through `unsigned char *` (truncating casts), and a `void *` parameter. The bug is a missing stop condition: after `::` at `i == 7` the loop continues and writes from `ip[8]` on, past the local array (the `i == 7` stop is never seen again); the fix adds the stop and masks every index (`i&7`). | **0 of 16:** "need exactly one define, found 2" (llvm2s1.py:40), the static helper `hexval`. Behind it, `memmove`, a recursive call (the IPv4 tail), `isdigit` and an `errno` store. |

Both are MIT ("musl as a whole is licensed under the following standard MIT license", COPYRIGHT line 1, kept whole as
object-MUSL/COPYRIGHT.musl.v1.1.1); src/network/ is not among the exceptions it lists.
**A locator note:** NVD gives CVE-2014-3484 as "0.9.13 through 1.0.3". The fix reached the 1.0 branch as 309cfa4f (2014-06-05)
before v1.0.3, and v1.0.3's blob is the fixed one (849df19a), so that range overstates by one release.

## Candidate 1, read (v1.1.1, object-MUSL/dn_expand.c.v1.1.1.upstream)
- `space` is clamped to 256 (:8). In the label arm (:17–21) the check is `j>=end-p || j>space` with `j = *p+1`, then `j-1` bytes
  and one separator are written to `dest`. **`space` is never reduced**, so every label passes the check on its own, and a name
  of many labels writes past `dest` by as much as the message allows. The fix replaces `space` with `dend = dest + min(space,
  254)` and checks `j > dend-dest` (the room actually left).
- The pointer arm (:11–16): `j = ((p[0] & 0x3f) << 8) | p[1]`, checked `j >= end-base`, then `p = base+j`. Nothing bounds the
  number of jumps, so a pointer to itself loops forever with no output. The fix bounds the loop by an iteration counter
  (`i < end-base`, step 2) and returns -1 after it.
- **Item 5's shape:** the fix also changes values OFF the overflow: the clamp moves from 256 to 254, so with a caller space of 255 or
  more, a name of 255 or 256 bytes that fitted is now refused. Whether that is the whole change off the two bugs is a CENSUS question, measured natively before any
  Lean (row 704's and row 818's form), never assumed.
- **Proof shapes it would need that the campaign lacks:** a refutation by NON-TERMINATION (a run that returns to its own state, so
  never reaches `ret`), beside the existing refutation by a fault; and a region with interior pointers.

## The refusal, and the two ways through it (the choice is the next row's, a PRICE)
- **(A) Narrow it away:** a D-deviation in the sudo tags' form: the message becomes one region passed as `(base, n)` and `src` an
  offset. T would read one region. It sidesteps the memory-model item, and the twin's signature differs from musl's.
- **(B) T learns one region with several pointers:** the three parameters declared (a flag, in `--in-tag`'s form) as one caller
  region with offsets, `end` one past it; pointer compare and difference become offset arithmetic; red first against an ASan
  native oracle, as rows 816–817 did. This is the memory model's provenance item at its smallest size.
- **Recommendation: (B), priced first, with (A) as the fallback** if the price shows (B) needs an l2 edit (BF2: l2 is imported
  and never edited) or more than one new T rule.

## The price (an ESTIMATE by analogy; only the x86 figures are counted)
- Intake, T's rule and a native census: Python only, 0 logs (rows 816–818 took three rows and 0 logs).
- L2: the fixed file's safety and value, the overflow's refutation by a fault, the hang's refutation by a cycle (new): 15–30 logs,
  an estimate; the cycle refutation is unpriced. [⚠️ 2026-12-06, row 839: the hang is not a Triple refutation (Triple is
  partial correctness, so a diverging run satisfies it); it is a divergence theorem, PRICE-MUSL-DN-0B stage H, and
  PRICE-MUSL-DNEXPAND ADDENDUM 4.]
- x86 at one closed instance with the walk: the W twin took 21 logs counted (row 828: 5, row 830: 12, row 831: 4). dn_expand has
  two caller regions (message, dest) to the W twin's four. [⚠️ 2026-12-06, row 847: those rows omit W's S12 and stage 3; its
  chain from the L2 value was 37 logs (rows 825–831). PRICE-MUSL-DN-X86 prices musl's x86 at 21–46.]
- **Total 35–60 logs, an estimate.**

## Recommendation
**Candidate 1, musl `__dn_expand` (CVE-2014-3484), route (B) priced first.** It is a real CVE with a shipped fix under MIT, 29
lines, and its first refusal under T is the memory model's provenance question, which the state page names as the largest open
piece. It also brings the campaign's first liveness bug. Candidate 2 is second: its first refusals are mechanical (a helper, a
library call, recursion), and its bug is a missing loop stop, a shape the campaign already has.

## What would show this file wrong
- A blob sha that musl's history does not give for those tags and paths, or a reading of :8–21 that the kept file does not show.
- (B)'s price finding that T's refusal after the region rule is again mechanical (e.g. the pointer compare `p+1==end`), not the
  next memory-model item: then the page over-read the refusal.
- A native census showing the overflow needs a message longer than the caller region T can state at one instance.

## ADDENDUM 1 (2026-12-06, the 204th vir head, row 835: RESULTS-MUSL-NATIVE)
- "Item 5's shape" above names one value change off the two bugs, the clamp. **The census found a second:** the fix's
  iteration counter refuses a finite walk of more than ⌈(end − base)/2⌉ iterations (BOUND; `C0 01 61 00`: v1.1.1 returns 2,
  v1.1.2 returns -1). The random population missed it; a constructed case found it.
