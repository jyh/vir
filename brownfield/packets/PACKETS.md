# The fix packets — c-ares CVE-2016-5180 and sudo CVE-2021-3156 (STATUS-vir row 757, first half)

Written 2026-12-05 by the 180th vir head (no Lean). Each packet is the brownfield square's five parts in one place, every part
cited to a checked artifact (FIX-PACKET-AUDIT has the census and its searches; RESULTS-HARDENED-RJ-1 closed its gap 1). The two
`.diff` files beside this page are GENERATED from the frozen upstream blobs, never edited:
`diff -u --label a/<f> --label b/<f> <old>.upstream <new>.upstream` (object-CARES/ares_create_query.c.cares-1_11_0 → 1_12_0;
object-SUDO/sudoers.c.SUDO_1_9_5p1 → 5p2).

## c-ares CVE-2016-5180 (`ares_create_query`, 1.11.0 → 1.12.0)
1. **The diff:** packets/cares-CVE-2016-5180.diff (132 lines, FOUR hunks; corrected by the 181st head, this line said "one
   hunk"). The first (@@ -85,57 +85,31) is the size count: 1.12.0 replaces it with `strlen(name) + 2 + …`. The vulnerable count
   is upstream lines 101–113, extracted verbatim as object-CARES/cares_count.c (its line 17 says so), whose debug locations the
   translated term carries. The other three change the writer's exits (`free (buf)` before each early return; at the end, the
   255-byte check on the WRITTEN length and the output pointers), which the extraction drops (extract_cares.py D2, D3, D6), so
   their changed lines reach no T block but the `while.body` the dot test shares (packets/HUNK-LOCS.md).
2. **The invariant, one sentence** (written here; RESULTS-CARES-NATIVE.md:17 and PRICE-CARES-ITEM5-VERSIONS.md:20 are its
   material): *the size count treats a name's escaped final dot (`\.`) as its terminating period (`if (*name && *(p - 1) != '.')
   len++;`), so it omits one length byte and the encoder writes one byte past the buffer it was given.*
3. **The witness:** the name `\.` (CaresWit.lean, `bC`). Plain: RefuteCares.lean `p1_refuted` (by `decide`; T's run stuck at the
   probe of q0[2] from step 622, logs/t709-witness.out). Hardened: RefuteJ.lean `p1_refuted_j` (the same probe, from step 667).
4. **The patched code is safe and computes its value:** `cares_fixed_safe`, `cares_fixed_value`, `cares_size_value` (L2);
   `cares_fixed_x86_value`, `cares_size_x86_value` (x86); hardened `cares_fixed_cvj_safe`, `cares_fixed_cvj_value`,
   `cares_size_cvj_value`, `cares_fixed_x86j_value`, `cares_size_x86j_value`.
5. **Nothing changes off the bug:** `cares_item5`, `cares_versions` (L2); `cares_versions_x86` and hardened `cares_versions_x86j`
   (x86); hardened at L2 `cares_item5_j`, `cares_versions_j` (Item5J.lean, row 756, RESULTS-HARDENED-IJ-1).

**The AGENT-WRITTEN fix A1 (rows 761–762), the same five parts:** the diff packets/cares-CVE-2016-5180-agentA1.diff (ONE hunk:
one code line and its comment, against upstream's four hunks; chosen in DESIGN-CARES-AGENT-FIX by a native + T census of three
candidates); its blocks in packets/HUNK-LOCS.md (third pair); the witness `\.` unchanged; `cares_count_a1_value`, `cares_rel_a1`
(every name, no bug clause); `cares_versions_a1` (A1 and 1.12.0, one post on EVERY name, the bug's witness included). The packet
whole: RESULTS-CARES-A1-VERSIONS. Hardened at L2 (row 765, added by the 182nd head): `cares_count_a1_cvj_value` and
`cares_versions_a1_j` (GreenCaresA1J.lean, each its plain twin plus `hbyte`, last), RESULTS-CARES-A1-J. Hardened through x86
(row 771): `cares_count_a1_x86j_value` (S2B/X86KA1j.lean, G's statement by `#stmt_id`) and `cares_versions_a1_x86j`
(S2B/Item5X86EA1j.lean, on every name), RESULTS-CARES-A1-X86J-1 and -2. Both grounded at the name "a" (row 771 stage 2b):
closed witnesses `cares_count_a1_x86j_closedK` (S2B/X86WitKA1j.lean) and `cares_versions_a1_x86j_closedV` (S2B/X86WitEA1j.lean),
and their main sides with no resource disjunct, `cares_count_a1_x86j_mainK` (S2B/X86MainKA1j.lean) and
`cares_versions_a1_x86j_mainV` (S2B/X86MainEA1j.lean), RESULTS-CARES-A1-X86J-3.

## sudo CVE-2021-3156 (`unescape` in `set_cmnd`, 1.9.5p1 → 1.9.5p2; the packed-arguments form)
1. **The diff:** packets/sudo-CVE-2021-3156.diff (56 lines, 4 hunks). The verified fix is the LAST hunk (@@ -969,10 +970,22):
   `from[1] != '\0'` and the two room checks (D6, extracted as object-SUDO/unescape_packed_fixed.c, lines 36–37, 40, 45, against
   unescape_packed.c:36). The first three hunks (the `MODE_RUN`/`MODE_EDIT` conditions around the loop) are not modelled.
2. **The invariant** (RESULTS-SUDO-ITEM5-LEAN.md:37–38): *a lone trailing backslash makes the loop escape the argument's NUL, so it
   reads on into the next argument (or past the region) and writes more than the caller sized.*
3. **The witness:** V1 and V2 (SudoWitD6.lean). Plain: RefuteUnescD6.lean `p1_refuted_V1`, `p1_refuted_V2` (by `decide`; the
   native runs fault, logs/d6-native.out). Hardened: RefuteJ.lean `p1_refuted_V1j`, `p1_refuted_V2j`.
4. **The patched code is safe and computes its value:** `unesc_packed_safe`, `unesc_packed_value` (L2); `unesc_x86`,
   `unesc_x86_vT` (x86); hardened `unesc_packed_cvj_safe`, `unesc_packed_cvj_value`, `unesc_x86j`, `unesc_x86j_vT`.
5. **Nothing changes off the bug:** `unesc_item5` (L2; `p1_value_needs_domain` shows it false without the no-bug clause);
   `unesc_item5_x86` and hardened `unesc_item5_x86j` (x86: return values only, Item5X86Up.lean:5–7); hardened at L2
   `unesc_item5_j` (Item5J.lean, row 756, RESULTS-HARDENED-IJ-1), the hardened part-5 statement about the bytes written, its
   no-bug clause still necessary (`p1_value_needs_domain_j`, NeedsDomainJ.lean, row 760, RESULTS-HARDENED-NJ-1).

**The AGENT-WRITTEN fix B1 (rows 763 and 766; added by the 182nd head), the same five parts:** the diff
packets/sudo-CVE-2021-3156-agentB1.diff (ONE hunk, ONE line: upstream's escape test `from[1] != '\0'` alone, against upstream's
four hunks; chosen in DESIGN-SUDO-AGENT-FIX by a native + T census over sudo_item5's populations A and B, 40403 and 20202 cases,
its sizing hypothesis stated); its blocks in packets/HUNK-LOCS.md (its section "the AGENT-WRITTEN fix B1"); the witness V2, where p1 sticks, now a closed instance of B1's value triple;
`unesc_packed_b1_value` (no domain clause; S fits size) and `b1_removes_domain` (p1's value statement without its domain: false for
p1, true for B1); `unesc_versions_b1` (B1 and 1.9.5p2, one post on every input whose S fits size, the bug's included). All in
GreenUnescD6B1V.lean, L2. The packet whole: RESULTS-SUDO-B1-VALUE. Hardened at L2 (row 768): `unesc_packed_b1_cvj_value`,
`unesc_versions_b1_j`, `b1_removes_domain_j` (GreenUnescD6B1J.lean, each its plain twin plus `hbyte`, last), RESULTS-SUDO-B1-J.
Hardened through x86 (row 770): `unesc_b1_x86j_value` (S2B/X86Bj.lean, G's statement by `#stmt_id`) and
`unesc_versions_b1_x86j` (S2B/Item5X86Bj.lean, B1 and p2 at x86), RESULTS-SUDO-B1-X86J-1 and -2. Where the caller under-sizes, p2 returns NULL
and B1 faults (row 763); no theorem here speaks there. Both grounded at row 744's input (row 774): S2B/X86WitBj.lean applies each at
every closed argument (library `example`s, no `NoBug` premise), and `unesc_b1_x86j_value_mainBj` is B1's main side with no resource
disjunct, RESULTS-SUDO-B1-X86J-3 (row 771 stage 2b's instrument had read both UNGROUNDED: the price had omitted the stage).

## musl CVE-2014-3484 (`__dn_expand`, v1.1.1 → v1.1.2; added by the 219th head, STATUS-vir row 859)
1. **The diff:** packets/musl-CVE-2014-3484.diff (34 lines, THREE hunks), GENERATED by `diff -u --label a/src/network/dn_expand.c
   --label b/src/network/dn_expand.c object-MUSL/dn_expand.c.v1.1.1.upstream object-MUSL/dn_expand.c.v1.1.2.upstream` (blobs
   96adf37e4a9f → 849df19a13cf; upstream commit b3d9e0b94ea7, SURVEY-S2B-EIGHTH). Hunk 1 (@@ -4,10 +4,11) replaces the clamp
   `if (space > 256) space = 256;` with `dend = dest + (space > 254 ? 254 : space)` and the endless `for (;;)` with an iteration
   counter, `for (i=0; i < end-base; i+=2)`. Hunk 2 (@@ -16,7 +17,7) changes the label's room test from `j>space` to
   `j>dend-dest`, which shrinks as dest advances. Hunk 3 (@@ -24,6 +25,7) adds `return -1;` after the loop, the counter's exit.
   The verified text is the whole function (object-MUSL/dn_expand_fixed.c is v1.1.2 less two lines, `#include "libc.h"` and
   the `weak_alias`), so all three hunks reach the term. Its hunk map is packets/HUNK-LOCS.md's section "musl CVE-2014-3484"
   (added by row 863; until then tools/hunk_locs.py named neither musl nor dn_expand): every changed line of the three hunks maps.
2. **The invariant, one sentence** (written here; RESULTS-MUSL-NATIVE N1–N2 and SURVEY-S2B-EIGHTH row 1 are its material): *the
   room test compares each label's length with `space`, which never shrinks as dest advances, so a name of several labels writes
   past dest's cells; and the walk has no bound, so a compression pointer that leads back to itself never stops.*
3. **The witnesses** (hardened term, B1 ASSUMED: end and src are offsets into base's region within its length): the overflow,
   `Brownfield.DNR.v1_refuted_D1` (census case T1, the message `03 61 62 63 03 64 65 66 00`, space 4; T's run sticks at
   movechk's probe of dest's cell 4), RESULTS-DN-R; the hang, `Brownfield.DNH.v1_diverges_D3` (case T2, `C0 00`; every
   configuration the run reaches has a step), RESULTS-DN-H. Natively, T1 faults (ASan WRITE at DEST+4) and T2 hangs
   (RESULTS-MUSL-NATIVE N1, N2).
4. **The patched code is safe and computes its value:** L2, `dn_claim : DnClaim` (GreenDnJ4.lean, RESULTS-DN-S4): for every
   input under B1, SpaceOK and MsgLen, the term never faults and, IF it returns, returns `dnSpec`'s value with dest as stated.
   x86: `S2BE.dn_compile` (SrcDnT.lean, RESULTS-DN-X86-S3D); hardened `dn_x86j_value` and `dn_x86j_out` (X86Dn.lean,
   X86OutDn.lean, RESULTS-DN-X86-X12), closed at D4 (RESULTS-DN-X86-WITRUN), grounded (RESULTS-HEADLINE-DN-GROUND), and their
   main sides `dn_x86j_value_main_d4`, `dn_x86j_out_main_d4` with no resource-exit branch (RESULTS-DN-X86-MAIN).
   **And it stops, on every input (row 862, at L2):** DnClaim is partial correctness (RESULTS-DN-S4, its LIMITS);
   `Brownfield.DNV.Tot.dn_total` (DnTotal.lean, RESULTS-TRIPLEH-H3) is the same claim TOTAL: under B1, SpaceOK, MsgLen and
   Bytes, every ⟶₂ run of v1.1.2's closed term (any disjoint frame) REACHES a `ret`, never faults, and returns `dnSpec`'s value
   with dest holding the spec's cells (`TripleH`, Brownfield/TripleH.lean, RESULTS-TRIPLEH-H1; DnClaim's proof regenerated
   against it, RESULTS-TRIPLEH-H2). At D3 the hang's pair stands on one semantics: v1.1.1's run never stops
   (`v1_diverges_D3`), v1.1.2's reaches a `ret` (`dn_total_D3`). The x86 statements above carry the partial claim; there,
   termination stands at D4 (rows 856, 858), not on every input.
5. **Nothing changes off the bug, on a stated domain (row 860, at L2, TOTAL):** `Brownfield.DNV.Item5.dn_item5 : DnItem5`
   (DnItem5.lean, RESULTS-MUSL-ITEM5-P5D): on `DNS.dnDom1` (v1.1.1's walk ends within v1.1.2's bound, (end + 1) / 2
   iterations, and every label it copies keeps |out| + b + 1 ≤ min(space, 254)), v1.1.1's closed term and v1.1.2's satisfy the
   SAME `TripleH`: neither faults, each RETURNS, each with `dnSpec`'s value and dest holding its cells. The native census had
   found the fix's two classes off the bugs (RESULTS-MUSL-NATIVE, its FINDING): CLAMP (254 for 256) and BOUND (a finite walk
   past the bound is refused); the domain excludes both, and it matches the census's native classes on all 611 cases
   (tools/dn_item5_domain.py, PRICE-MUSL-ITEM5). Each part of the domain is necessary: `dn_item5_nec : DnItem5Nec`
   (DnItem5Nec.lean, RESULTS-MUSL-ITEM5-P5E) gives, per class, a closed witness meeting every other hypothesis where the
   conclusion fails: OVERFLOW (D1, census T1: v1.1.1 faults), CLAMP (D5, census T4: v1.1.1 returns 256, the spec −1), BOUND
   (D6, census T11: v1.1.1 returns 2, the spec −1), HANG (D3, census T2: v1.1.1 never stops).

**The AGENT-WRITTEN fix M2 (rows 861, 863–865):** the diff
packets/musl-CVE-2014-3484-agentM2.diff (ONE hunk, −1 +2, against upstream's three: the room shrinks, `space -= j;` after the
label's room test, and a pointer must point before itself, `j >= p-base` for `j >= end-base`; the clamp stays 256). It is
GENERATED by tools/mk_musl_m2.py, which applies musl_fix_candidates.py's M2 edits to the v1.1.1 blob. M2 was chosen in
DESIGN-MUSL-AGENT-FIX by a native and T census of three candidates and three single-change controls over 616 cases. Its blocks are in packets/HUNK-LOCS.md (its last
section). T's hardened term TL_dn_expand_m2_mcvj differs from v1.1.1's in 4 of 28 blocks: 11 and 18 in their steps, 20 and 21 in
fresh binder names only (object-MUSL/dn-m2-blocks-863.out). On the object's own bytes, native ASan and T agree with the pinned
model on all 616 cases (object-MUSL/dn-m2-agree-863.out). Its spec `DNS.dnSpecM2` ends at fuel `dnBoundM2` = src + 2·max(cap, 0) + 1,
cap = min(space, 256) (`walkM2_ends`, RESULTS-MUSL-M2-SPEC). Over T's hardened term M2 is TOTAL with no hypothesis beyond the caller's:
`Brownfield.DNV.M2.dnM2_total` (GreenDnM2H2.lean, RESULTS-MUSL-M2-TERM): under B1, SpaceOK, MsgLen and Bytes, the spec returns
some r and every run of M2's closed term returns r's value with dest holding r's cells; at D1 and D3, where v1.1.1 faults and
hangs, M2 returns −1. Its part 5 is `dn_versions_m2` (DnVersionsM2.lean, RESULTS-MUSL-M2-VERSIONS): where v1.1.1's spec
returns r having followed only backward pointers, with every label it copies inside min(space, 256), v1.1.1's term and M2's
meet the same post. Both clauses are needed (`x4_outside`: a forward pointer; `c_outside`: a 265-byte name in space 300), so
M2's classes off v1.1.1 are FORWARD and a name past 256 bytes; it has no BOUND class. All of it is at L2. **[Corrected
2026-12-07, rows 874–876; this read "M2 has no x86 statement" until then.]** M2 now has x86 statements, `dnM2_x86j_value`
and `dnM2_x86j_out` (RESULTS-DN-M2-X86-X12), over stage 3's `dnM2_compile` (RESULTS-DN-M2-X86-S3D), and both apply at D4
with every premise closed but the source run (RESULTS-DN-M2-X86-WIT; the run itself is row 876's step R). Both are closed at
D4 (RESULTS-DN-M2-X86-WITRUN), grounded (RESULTS-HEADLINE-DN-M2-GROUND), and their main sides `dnM2_x86j_value_main_d4`,
`dnM2_x86j_out_main_d4` (S2B/X86WitDnM2Main.lean) have no resource-exit branch (RESULTS-DN-M2-X86-MAIN, row 877).
**Against upstream's fix v1.1.2 (row 880, at L2):** `Brownfield.DNV.M2V.dn_versions_m2_v112` (DnVersionsM2V112.lean,
RESULTS-MUSL-M2-VERSIONS-V112): where v1.1.2's walk follows only backward pointers, ends before its counter, and refuses no
label at its room of 254 that M2 accepts at 256, v1.1.2's term and M2's meet the same post, v1.1.2's spec value. Each clause
is needed (`fwd_outside`, `bound_outside`, `clamp_outside`), and the two differ in both directions off it: M2 is STRICTER at a
forward pointer and MORE PERMISSIVE at v1.1.2's counter and its 254 clamp (the model census, PRICE-MUSL-M2-VERSIONS-V112).
At x86 (row 881), in B1's form: `dn_versions_m2_v112_x86j` (S2B/X86VersionsDnM2.lean, RESULTS-DN-M2-VERSIONS-X86). Inside
BACK2, every terminating run of v1.1.2's compiled code and of M2's, each at its own layout, returns v1.1.2's spec value or
takes the resource exit. Witnessed at D4 and GROUNDED (row 882, `dn_versions_m2_v112_x86j_main_d4`,
S2B/X86VersionsDnM2Wit.lean, RESULTS-DN-M2-VERSIONS-X86-WIT): there both compiled codes reach `done` with v1.1.2's spec
value, no hypothesis and no resource-exit branch.

## The hunk map (row 757's second half)
packets/HUNK-LOCS.md, GENERATED by tools/hunk_locs.py (selftest 8/8, six red arms): every line of every hunk, upstream line →
extraction line (exact text) → the .ll's `!DILocation`s (the `!DIFile` MD5 must be the extraction file's) → T's blocks (T's own
parser; tag = label index, checked equal to `translate`'s labels and table under every accepting flag set). It confirms the
sudo prose above mechanically (p2 lines 36–37, 40, 45; p1 line 36) and corrected the c-ares hunk count.
