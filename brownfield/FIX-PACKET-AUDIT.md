# FIX-PACKET-AUDIT — the five packet parts for the two bug/fix pairs, plain and hardened (row 753)

Written 2026-12-05 by the 180th vir head on local branch `brownfield-layer` (no Lean). The five parts are the brownfield square's
fix packet: (1) the source diff at the file and line the debug locations name; (2) one sentence stating the violated invariant
in source terms; (3) a witness input that makes the old code fault, checked by running it; (4) a proof that the patched code is
safe; (5) a proof that the patch changes nothing for inputs that never hit the bug. The census was read by a read-only search
agent over brownfield/; its citations were spot-checked against the files before this page (the sudo packet lines, three
refutation theorems, the x86 item-5 caveat, the t709 witness line, the list of item-5/version theorems, and that no refutation
file touches a hardened term). Paths are under brownfield/ and Brownfield/.

## A. c-ares CVE-2016-5180 (1.11.0's count under-sizes a name ending in an escaped dot; fixed in 1.12.0)
| part | plain | hardened |
|---|---|---|
| 1 diff | partial: both upstream files kept whole (object-CARES/ares_create_query.c.cares-1_11_0.upstream, …1_12_0.upstream; the fix commit named in object-CARES/CMD.txt); the lines named in prose (object-CARES/cares_count.c:17, cares_size_fixed.c:17; ERRATA-CARES.md:7); no diff file, and no mechanical link from a debug location to the fix line | the same sources (no hardened artifact is owed: T's flags change the term, not the source) |
| 2 invariant | **not written as the packet's sentence**; near: RESULTS-CARES-NATIVE.md:17 ("p1 … under-sizes the name part by ONE byte on exactly the names whose last label ends in an escaped dot"; *row 1122:* and that the writer accepts, `RESULTS-CARES-OWN.md`, "Which names"; *row 1130:* and that the NAME ends on that dot, with no closing dot behind it) | — |
| 3 witness | CaresWit.lean (`bC`, the name `\.`); RefuteCares.lean `p1_refuted` (by `decide`); logs/t709-witness.out:5 (T's run: p1's writer stuck at step 622, a load index fault); the native run's figures in RESULTS-CARES-NATIVE.md, its output not committed | **none**: no refutation is over a hardened term |
| 4 patched code | `cares_fixed_safe`, `cares_fixed_value`, `cares_size_value` (L2); `cares_fixed_x86_value`, `cares_size_x86_value` (x86) | `cares_fixed_cvj_safe`, `cares_fixed_cvj_value`, `cares_size_cvj_value`; `cares_fixed_x86j_value`, `cares_size_x86j_value` |
| 5 no change off the bug | `cares_item5`, `cares_versions` (L2, GreenCaresItem5, GreenCaresVersions); `cares_versions_x86` (x86, Item5X86Ev) | **x86 only**: `cares_versions_x86j` (Item5X86Ej) |

## B. sudo CVE-2021-3156, the packed-arguments form (1.9.5p1's `unescape`; fixed in 1.9.5p2, D6)
| part | plain | hardened |
|---|---|---|
| 1 diff | partial: RESULTS-SUDO-ITEM5-LEAN.md:36 ("The source diff is upstream's (object-SUDO's two blobs). In D6 it is `from[1] != '\0'` plus two room checks"); the extracted functions' lines (object-SUDO/unescape_packed.c:36 against unescape_packed_fixed.c:36–37, :40, :45) match their .ll debug lines; no diff file | the same sources |
| 2 invariant | RESULTS-SUDO-ITEM5-LEAN.md:37–38 (*a lone trailing backslash makes the loop escape the argument's NUL, so it reads on into the next argument (or past the region) and writes more than the caller sized*) | — |
| 3 witness | RefuteUnescD6.lean `p1_refuted_V1`, `p1_refuted_V2` (by `decide`); logs/d6-native.out (the native runs fault); the one-argument form in RefuteUnesc.lean | **none** |
| 4 patched code | `unesc_packed_safe`, `unesc_packed_value` (L2); `unesc_x86`, `unesc_x86_vT` (x86) | `unesc_packed_cvj_safe`, `unesc_packed_cvj_value`; `unesc_x86j`, `unesc_x86j_vT` |
| 5 no change off the bug | `unesc_item5` (L2, GreenUnescD6P1V; with `p1_value_needs_domain`, which shows it false without the no-bug clause); `unesc_item5_x86` (x86) | **x86 only**: `unesc_item5_x86j`; and Item5X86Up.lean:5–7 says the x86 theorems carry no region's contents ("the bytes user_args holds are item 5 at L2 only"), so the hardened sudo pair has no part-5 statement about the bytes written |

## The gaps, ranked as next items
1. **Part 3 hardened, both pairs (Lean, small).** No fault witness over a hardened term. A hardened claim adds `hbyte`; the
   witness would show that premise does not hide the bug: the hardened vulnerable term still faults on the bug input (`\.` for
   c-ares, a lone trailing backslash for sudo), whose cells are all bytes. One `decide` refutation per pair over the hardened
   term, in the shape of `p1_refuted` / `p1_refuted_V1`.
2. **Part 5 hardened at L2, both pairs (Lean, medium).** `cares_item5`/`cares_versions` and `unesc_item5` have no hardened L2
   twins; for sudo this is the only part-5 statement about the bytes written.
3. **Part 2, c-ares (no Lean).** The packet's one sentence is not written; the near-matches above are its material.
4. **Part 1, both pairs (a tool, no Lean).** The diffs exist only as two whole upstream blobs plus line numbers in prose; a
   generated diff with each hunk mapped to the translated term's debug locations would make the packet's first part mechanical.

## Limits
- The census is a text search; a part stated in words it did not try reads "not found". The searches behind each "none" or
  "not written": diff files, `find` for `*.diff`, `*.patch`, `*diff*` (only a translator diff and tools/diff/ harnesses);
  invariant, `violated invariant|invariant, one sentence|the violated` over every .md (hits: RESULTS-SUMCOPY-SQUARE and
  RESULTS-SUDO-ITEM5-LEAN only); hardened witness, every file using `stuckAt`/`refute_of_stuck` (TLRefute, RefuteUnesc,
  R2Refute, RefuteUnescD6, RefuteCares, RefuteP, Witness) holds 0 hardened-term names (control: X86Ej holds one); hardened
  L2 item 5, every `theorem …item5…|…versions…` under Brownfield/ (L2: `cares_item5`, `cares_versions`, `unesc_item5` only).
- "Checked by running it" is satisfied by `decide` over T's term and by the native runs; the c-ares native output is not
  committed, so that part rests on the recorded figures.

## ADDENDUM 1 (2026-12-05, after row 755)
Gap 1 is closed: `p1_refuted_j`, `p1_refuted_V1j`, `p1_refuted_V2j` (RefuteJ, over the `--poison-join` terms) hold, so part 3 exists hardened for both pairs (RESULTS-HARDENED-RJ-1). The tables above describe the tree at 7c8b008 and stand as written.

## ADDENDUM 2 (2026-12-05, after row 756)
Gap 2 is closed: `cares_item5_j`, `cares_versions_j`, `unesc_item5_j` (Item5J.lean, over the hardened cap-var instances, each
its plain twin plus `hbyte`) hold, so part 5 exists hardened at L2 for both pairs, for sudo the statement about the bytes
written (RESULTS-HARDENED-IJ-1). Gaps 3–4: packets/PACKETS.md (row 757's first half); the hunk-to-debug-location tool remains.

## ADDENDUM 3 (2026-12-05, after row 757's second half)
Gap 4 is closed: tools/hunk_locs.py maps every hunk line to T's blocks through the extraction files and the .ll debug locations
(packets/HUNK-LOCS.md). It found the c-ares diff has FOUR hunks, not the one PACKETS.md first said (corrected there); the three
it added are writer exits the extraction drops.

## ADDENDUM 4 (2026-12-05, after row 760)
Part 5's plain companion `p1_value_needs_domain` (the no-bug clause is necessary) now has its hardened twin over the cap-var
instance `unesc_item5_j` is about: `p1_value_needs_domain_j` (NeedsDomainJ.lean, RESULTS-HARDENED-NJ-1).
