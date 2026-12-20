# PRICE-STEPS-ADLER-J — a step bound for adler32_z's HARDENED term, and what hardening costs it (STATUS-vir row 1025)

Written 2026-12-20 by the 309th vir head, BEFORE any line of a checker, a claims script or an instance for it. Nothing here is
proved; it is a price read off one printer run. The program is the term `adler_x86j_reaches` is about, `lower2T Γaj (eTyAj …)`:
zlib's adler32_z translated by T with `--cap-var --poison-join`. Row 996's bound, `adler32_x86_steps` (within 242,729 + 620 · len
steps), is about the same function's PLAIN term (`--cap-var`); the two differ only in the flag.

## What the printer shows (probes/steps2/AdlerJPaths.lean, log bf-1299; census by adlerj_census.py, its output adlerj_census.out)

- AdlerJPaths.lean is CaresPaths.lean (the fourth printer: loads, let-blocks and FAULT leaves printed) with the imports, the
  namespace and the printed terms changed by a script (kept in the seat's kit of row 1025). It prints two reports:
  the plain term, then the hardened one, each at `eTy… 1 100` with AdlerPaths.lean's 2 entry words and 40 labels.
- **C1, a control on the printer:** the plain report, read into adler_claims.py's structure (`@s` dropped, loads and let-block
  brackets set apart, every unfollowed `<…>` read as the first printer's `?`), is EQUAL to the first printer's log of the same term
  (bf-1219, read by adler_claims.py's own `parse`): 40 labels, 51 paths, the same kinds, targets, prices, tests and words in the
  same order. Two plants red it: a price changed by 1 (one difference) and a word `w5-1` changed to `w5-2` (two).
- **The hardened term:** the same 31 labels (0 to 30), the same 41 calls and 1 return, the same words on every call, the same
  tests on the tracked words; added: 35 let-blocks (*36 counted per path in adlerj_census.out: label 1's two paths share one; the read's F8*), one per load of the buffer, each the byte test `0 <=s M` and `M <=s 255` on
  the loaded cell, whose failing arm loads at index -1 and ends as a FAULT leaf (35 FAULT leaves). Labels 1, 11 and 27 test one
  byte each, labels 18 and 24 (the two DO16 bodies) sixteen each; the other 26 labels are unchanged.
- **Each tested byte costs 57 steps more:** labels 1, 11 and 27 +57, labels 18 and 24 +912 (16 · 57). The cycles, plain to
  hardened: `while (len--)` for len < 16 (10 -> 11 -> 10) 3,419 to 3,476 a byte; the inner `do { DO16 } while (--n)`
  (18 -> 19 -> 18) 9,893 to 10,805 a trip of 16 bytes; the tail's `while (len >= 16)` (23 -> 24 -> 23) 10,369 to 11,281 a trip of
  16 bytes; the tail's `while (len--)` (26 -> 27 -> 26) 4,603 to 4,660 a byte; the NMAX loop's outer cycle with one inner trip
  (16 -> ... -> 20 -> 16) 15,038 to 15,950.

## What hardening costs, on this function
57 x86-model steps of the step price per byte that the program loads (*a difference of upper bounds over different premises, see RESULTS; the read's F1*), on every loop: c-ares's count (row 1021) paid the same 57 per tested load.
On adler32_z every byte is loaded once, so the per-byte rate of the bound rises on each of the four loops; the claims model
derives the new rates and the new `a`, by the rule of row 996's (the rate of a 5,552-byte NMAX block, rounded up). The figures
above are differences of printed prices, per path, from one run of one printer; they are not yet a difference of two proved bounds.

## Which checker: none of the five takes this term
- **StepsCheck2** (row 996: two words on a box, the 32-bit forms, a claim with no rate taking any word) is what the plain term
  needs, for len (word 5) and the inner counter n (word 7, a 32-bit word counted down while len stays). It refuses every let-block:
  `chk2`'s letE arm is `false` on a first part that is not a return (StepsCheck2.lean:234-238), and it has no FAULT arm.
- **StepsCheckK** (row 1010) has the let-block (`chkLet`, StepsCheckK.lean:30-57) and the FAULT leaf (`negIdx`, a load at a
  negative constant index, StepsCheckK.lean:20-27), but over StepsCheckL's words: one word x and one gap d = len - index, no 32-bit
  forms, no "rate 0 takes any word". The inner loop's n is beyond it, as AX3 (the one-word checker) showed at row 996.
- StepsCheckG and StepsCheckZ are K's with other measures; neither has two words with the 32-bit forms.

## The route, by the G precedent (row 1010: mk_g0.py put K's let-block rules into a copy of L)
1. **StepsCheck2K.lean**, generic, names no program, imports StepsCheck2 and StepsCheckK as they are and edits neither:
   `chkLet2` (K's `chkLet` over StepsCheck2's AV2 and box: no `zi`, no `ldRef`, since StepsCheck2 learns nothing from a load; the
   FAULT arm by K's `negIdx` on AV2's `con`), `chkK2` (`chk2` with K's letE arm), `labelsK2`, `refusedK2`, and their soundness:
   the cost lemmas, `chkLet2_sound`, `chkK2_sound` (every arm of `chk2_sound` again, as K re-proved L's), `cheap_labelK2`,
   `cheap_mainK2`. K is 463 lines over L; the port is K's text with StepsCheck2's names, by a script, then by hand where the
   vocabularies differ (the box over two words, `mopA2 P.w32 B`, `callOk2`).
2. **A baseline:** row 996's 31 claims (X86AvSteps.lean's table) accepted by `labelsK2` on the plain term, which has no let-block:
   the new checker must take what the old one took.
3. **The claims model:** adler_claims.py with adlerj_census.py's reader and a FAULT path taken as a leaf (its price only, as
   `chkLet`'s FAULT arm checks), the rates of its design read from the cycles' prices (row 996 wrote them into `design_for`). Its run
   on the plain report must give row 996's table line for line (a control), then the hardened table, its `a`, its controls.
4. **PREDICTIONS-STEPS-ADLER-J** pinned; then the instance X86AvjSteps.lean and its controls by a generator from mk_av_steps.py
   (Avj's names; `adler_x86j_reaches`'s premises as text, compared by premises_same.py), and the closed call from ClosedAvj.lean's by
   mk_closed_steps.py; RESULTS-STEPS-ADLER-J with the two bounds' difference; a non-author read.

Estimate: the checker 3 to 8 builds (K's arms took 3 at row 1010, the port is mechanical where K's text is reused, the risk is
`chkK2_sound`'s call arm, which is `chk2_sound`'s and not K's), the instance, its controls and the closed call 3: 6 to 11 builds.
No executor is needed for the port; a non-author read at the end.

## Wrong if
A path of the hardened report that this page says StepsCheck2 refuses is accepted by `chk2` (the claims model's walk with the
first checker's rules would show it), a label's price differs from these when the claims model reads the same log, or a let-block
holds a call or a store (the census prints none: `chkLet2` would refuse a call, as K's does).
