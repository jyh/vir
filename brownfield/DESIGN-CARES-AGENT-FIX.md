# DESIGN — an AGENT-WRITTEN fix for c-ares CVE-2016-5180 (STATUS-vir row 761; no Lean)

Written 2026-12-05 by the 181st vir head on local branch `brownfield-layer` at dbf101f. The square's packet part 1 asks for "the
source diff, at the file and line the debug locations name (mechanical map, agent-written diff)" (seat brief
of 2026-11-28 on the square); O111 asks for fixes "as easy to understand as possible". Both packets so far carry
UPSTREAM's fix: c-ares 1.12.0 replaced the whole size count with `strlen(name) + 2 + …` (hunk 1, `@@ -85,57 +85,31 @@`,
packets/HUNK-LOCS.md). This note measures three agent-written patches to the 1.11.0 count and chooses one. Nothing here is a
prediction; row 762 pins predictions before any Lean.

## The bug, in the count's own terms
The count (object-CARES/cares_count.c, upstream 1.11.0 :101–113 verbatim) adds one length byte for the last label "unless the
name is empty or ends with a period", testing `*(p - 1) != '.'`. When the name ends in an ESCAPED dot (`\.`), that last byte is
a label character, not a terminating period, so the count omits one length byte and the writer writes one byte past the room
(RESULTS-CARES-NATIVE: 191 of 5,471 names, each exactly one byte past).

## The candidates (tools/cares_fix_candidates.py; each applied by exact replacement, each `old` occurring once)
| id | the patch | its one-sentence reason | diff |
|---|---|---|---|
| A1 | `if (*name && *(p - 1) != '.')` → `if (*name)` | reserve the last label's length byte for every non-empty name; a name that ends in a real '.' gets one spare byte | −1 +1 |
| A2 | `int esc = 0;`, `esc = (*p == '\\' && *(p + 1) != 0); if (esc) p++;`, `if (*name && (*(p - 1) != '.' \|\| esc))` | a final '.' ends the name only when it is not the second byte of an escape pair | −2 +4 |
| A3 | `if (*name && (*(p - 1) != '.' \|\| (p - name >= 2 && *(p - 2) == '\\')))` | a final '.' preceded by a backslash is escaped | −1 +1 |

## Measured (logs/cand761-cares-fix.out, `python3 -I tools/cares_fix_candidates.py OUTDIR`, row 708's census population)
Population: "5471 names; endsEsc 191; ending in an unescaped '.' 1178". Every row: native (clang -O0 + ASan, the room exactly the
version's size) and T (intake, then T's interpreter on every name); "T disagrees with native on 0 of 5471" for all five rows.

| row | ASan reports | vs p2 (what the caller sees) | room slack (size − bytes written; `dot` = names ending in an unescaped '.') | T intake |
|---|---|---|---|---|
| p1 (1.11.0) | 191 | "BREAK/bug 191, EQ/off 5280" | "dot:0 575, dot:1 1, other:0 2747" | ACCEPTED |
| p2 (1.12.0) | 0 | "EQ/bug 191, EQ/off 5280" | "dot:1 139, dot:2 309, dot:3 128, other:0 570, other:1 1455, other:2 848, other:3 64, other:32 1" | ACCEPTED |
| A1 | 0 | "EQ/bug 191, EQ/off 5280" | "dot:1 575, dot:2 1, other:0 2938" | ACCEPTED |
| A2 | 0 | "EQ/bug 191, EQ/off 5280" | "dot:0 575, dot:1 1, other:0 2938" | ACCEPTED |
| A3 | 0 | "EQ/bug 191, EQ/off 5280" | "dot:0 526, dot:1 50, other:0 2938" | ACCEPTED |

(1,957 names make the writer return −1 before writing; they have no slack and are EQ in every row.)

What the numbers say:
- All three patches are safe on the census and change nothing a caller sees against the shipped fix (p2) on any name, the bug's
  191 included. Upstream's fix allocates loosely (slack up to 3, and 32 on one name); every agent patch is tighter.
- **A2 is exact:** its sizes equal p1's on every off-bug name (its slack row is p1's with the 191 bug names moved from FAULT to 0),
  so it changes not even the allocation off the bug.
- **A1 spends one byte:** exact on the 2,938 names not ending in '.' (the bug's included), one spare byte on the 575 that end in a
  real '.' and that the writer finishes, two on one (the root name ".", where p1 already had one; checked by the model, scratch:
  of the 1,178 names ending in an unescaped '.', the writer finishes 576 and p1's slack is 1 only at ".").
- **A3 is safe here but its reason is wrong.** It reads `*(p - 2) == '\\'` as "the final '.' is escaped", which is false for
  `\\.` (an escaped backslash, then a real terminating '.'): those 50 names get a spare byte. It cannot under-count (an escaped
  final '.' is always preceded by its backslash), but a patch whose one-sentence reason is false is not "easy to understand".

## The choice: A1
- **Smallest and plainest:** one conjunct deleted; its reason is one clause ("every non-empty name ends with a length byte for
  its last label, or a spare one"). The packet's diff also edits the comment above it, whose last sentence the patch makes
  false ("So add 1 unless name is empty or ends with a period."): row 762 replaces that sentence within the same line count, so
  the debug line numbers do not move.
- **Its cost is one byte on names ending in '.', invisible to callers** (EQ to p2 everywhere); in the real `ares_create_query` the
  reported length is `q - buf`, the bytes written, not the allocation.
- **Cheapest to prove** (priced from the plain files): `cntK = 1 + lc s + [0 < z ∧ last byte ≠ '.']` (GreenCaresCountV:73), so
  A1's count is `cntA1 = 1 + lc s + [0 < z]` = cntK + [0 < z ∧ last byte = '.']. Off the bug `cares_rel` already gives
  |enc s| ≤ cntK ≤ cntA1; ON the bug the name ends in '.', so cntA1 = cntK + 1, and the one new lemma is |enc s| ≤ cntK + 1 there
  (term-free, beside cares_rel's `enc_le`). Then the 1.11.0 writer in A1's room is `cares_p1_value_tight` (exists) with no
  premise but the name's, and item 5 against p1 and p2 is a composition (cares_versions' shape). A2 would need its count's value
  proof to carry `esc` through the loop invariant (a new invariant, not a port), and an exact equality lemma.
- **Kept as the alternative:** A2, if the size itself must not change off the bug (a caller that sizes from the count).

## Row 762's route (PRICED; predictions first)
1. The object: object-CARES/cares_count_a1.c (A1 + the comment sentence, by a script with asserted replacements), its .ll by
   CMD.txt's recipe, T-cares_count_a1.out (t_modes, 16 runs), TL_cares_count_a1_mc (T --lean, layer + no-default + movechk).
2. `cares_count_a1_value`: the patched count returns cntA1; a GENERATED port of GreenCaresCountV (269 lines) where the final
   blocks differ (the `*(p - 1)` test is gone). 2–4 logs.
3. `enc_le_a1`: |enc s| ≤ cntA1 for every name (no endsEsc premise). 1–3 logs.
4. The packet: the writer in A1's room (cares_p1_value_tight), `cares_versions_a1` (A1 sizes and writes with p2's post on EVERY
   name, the bug's included) and item 5 against p1 (off the bug, the same post). 1–2 logs.
5. The hunk map over the agent's diff (tools/hunk_locs.py with a third pair: the extraction file against the patched one). 0 logs.
Total 5–10 logs at P2. Hardened twins (`--poison-join`) after, by the row 745 pattern.

## Limits
- The census population only (names under 70 bytes, row 708's); A1's safety for every name is row 762's theorem, not this table.
- The writer is 1.11.0's (`int len`, ERRATUM E1); labels under 2^31 − 1 bytes, as every c-ares theorem here.
- The candidates are this head's; they were not searched for by a tool, so "smallest" means smallest of three, plus the argument
  that A1 deletes the one conjunct the bug lives in.
