# The fix packets — c-ares CVE-2016-5180 and sudo CVE-2021-3156 (STATUS-vir row 757, first half)

Written 2026-12-05 by the 180th vir head (no Lean). Each packet is the brownfield square's five parts in one place, every part
cited to a checked artifact (FIX-PACKET-AUDIT has the census and its searches; RESULTS-HARDENED-RJ-1 closed its gap 1). The two
`.diff` files beside this page are GENERATED from the frozen upstream blobs, never edited:
`diff -u --label a/<f> --label b/<f> <old>.upstream <new>.upstream` (object-CARES/ares_create_query.c.cares-1_11_0 → 1_12_0;
object-SUDO/sudoers.c.SUDO_1_9_5p1 → 5p2).

## c-ares CVE-2016-5180 (`ares_create_query`, 1.11.0 → 1.12.0)
1. **The diff:** packets/cares-CVE-2016-5180.diff (132 lines, one hunk, @@ -85,57 +85,31): 1.12.0 replaces the whole size count
   with `strlen(name) + 2 + …`. The vulnerable count is upstream lines 101–113, extracted verbatim as object-CARES/cares_count.c
   (its line 17 says so), whose debug locations the translated term carries.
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
   `unesc_item5_j` (Item5J.lean, row 756, RESULTS-HARDENED-IJ-1), the hardened part-5 statement about the bytes written.

## Not done here (row 757's second half)
The mapping from each diff hunk to the translated term's debug locations is in prose (the extraction notes above), not made by
a tool; the square asks for it to be mechanical.
