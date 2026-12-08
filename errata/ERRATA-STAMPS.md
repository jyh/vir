# Errata to writing stamps in vir's dated records that have no errata file of their own

A dated record is never edited. Each entry below lists the stamps it corrects and leaves them as written. The file was opened on
2026-12-08 by row 950, vir's census of every time-of-day token in the tracked `.md` files at master ab5ce11b
(`stamps/stamp_census.py`; its predictions, runs and hand reading are in `stamps/`). The census flagged 46 tokens as later than
the commit that first carries them, or later than its author time. 28 are of this class: a time later than the commit that carries it. Of those, 8 were already in
errata (P-E1, I-E1, D-E3), 7 are in the predictions files (ERRATA-PREDICTIONS P-E2), and the 13 below are in records with no
errata file. The other 18 are not stamps of this class, and `stamps/KNOWN-STAMPS.tsv` gives the reason for each. A commit time is
the author date, which equals the committer date for every commit named here. A post is cited by its bus offset.

## S-E1 — the night of 2026-11-01: eleven times in RESULTS-1, RESULTS-2 and ERRATA.md run ahead of their commits
**The stamps.** Every time below is 2026-11-01, local. Each vir commit and post cited is PDT, before the clocks fell back at 02:00.
The bus clock shows the fall-back (01:58:49, then 01:04:27). A stamp from 02:00 on is PST.

| where | stamp | first commit | vir's post | stamp − commit (earliest reading) |
|---|---|---|---|---|
| RESULTS-1.md:1 (heading) | "2026-11-01 00:4x" | dd642cad 00:35:10 | 00:35:26 (@94,207,575) | +4 min 50 s |
| RESULTS-1.md:25 (Addendum 1) | "00:5x" | 6266a4ee 00:36:26 | 00:36:55 (@94,213,116) | +13 min 34 s |
| RESULTS-1.md:32 (Addendum 2) | "01:1x" | f2d3496b 00:38:48 | 00:38:59 (@94,214,922) | +31 min 12 s |
| RESULTS-1.md:45 (Addendum 3) | "01:2x" | 9c384eb7 00:39:40 | 00:42:58 (@94,224,534) carries its C1heq = 5 | +40 min 20 s |
| RESULTS-1.md:55 (Addendum 4) | "01:4x" | 651e78d8 00:42:44 | 00:42:58 (@94,224,534) | +57 min 16 s |
| RESULTS-1.md:52 (the annotation on Addendum 3) | "CORRECTED 02:4x" | e5f5ab12 01:12:42 | 01:12:57 (@94,269,280) | +2 h 27 min 18 s |
| RESULTS-2.md:1 (heading) | "2026-11-01 02:4x" | e5f5ab12 01:12:42 | 01:12:57 (@94,269,280) | +2 h 27 min 18 s |
| RESULTS-2.md:38 (Addendum 1) | "03:1x" | 9914e265 01:14:39 | — | +2 h 55 min 21 s |
| RESULTS-2.md:6 | "The 01:2x and 01:4x bus posts that said C1heq = 5" (two times) | e5f5ab12 01:12:42 | — | +7 min 18 s, +27 min 18 s |
| ERRATA.md:17 (E9's record) | "found by vir at 02:0x" | a7cf800d 00:46:24 | 00:46:36 (@94,236,609) names E9 | +2 h 13 min 36 s |

**What is true.** Each time is later than the commit that adds it, and later than vir's post where there is one, so none of them
is the time of writing. The order of record is the commit's. RESULTS-2.md:6 names posts by RESULTS-1's own stamps for Addenda 3
and 4. Only one post said C1heq = 5: vir's post of 00:42:58 (@94,224,534), whose body gives "amend-5 (C1 by role): C1heq = 5".
**Effect.** None on a score or an order. Every verdict in RESULTS-1 and RESULTS-2 is unchanged. E9 was found before its commit.
The same night's predictions stamps are ERRATA-PREDICTIONS P-E2, and its inputs stamps are ERRATA-INPUTS I-E1.

## S-E2 — RESULTS-10's 11-12 stamp "15:0x PST" is later than the line's commit
**The stamp.** RESULTS-10.md:126: "No Q6b proof or attempt was posted on the bus through byte 101,177,676 (15:0x PST)" (2026-11-12).
**What is true.** The line is first committed in ae93aecf at 2026-11-12 14:48:32 PST. Byte 101,177,676 is where vir's own post of
2026-11-12 14:48:51 PST begins (@101,177,676, row 275 DONE, which announces this line). So the read ended before
14:48:32 on 2026-11-12, at least 11 min 28 s before the stamp's 11-12 "15:0x".
**Effect.** None. The claim is about the bus through that byte, and the byte is right. Read its time as before 2026-11-12 14:48:32
PST. The 11-12 EOD cap the line is scored at is unchanged.

## S-E3 — l4/RESULTS-10-METAPRL-FRAME's 11-10 "measured 22:1x" is later than its commit and post
**The stamp.** l4/RESULTS-10-METAPRL-FRAME.md:134: "NOT REPRODUCIBLE FROM THE COMMIT (measured 22:1x, posted to the arm)" (2026-11-10).
**What is true.** The line is first committed in ec234278 at 2026-11-10 22:09:06 PST. vir's post to the arm has the same
second, 2026-11-10 22:09:06 PST (@100,095,334). The measurement came before both, so it is at least 54 s before 11-10 "22:1x".
**Effect.** None. The finding (`virl4_sem.prla` is byte-identical to 227736318's) is unchanged.
