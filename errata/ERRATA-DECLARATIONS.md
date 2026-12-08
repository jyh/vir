# Errata to the declaration files (`DECLARATIONS-*.md`)

A declaration file is pinned before what it declares and is never edited. Each entry below lists the sentences it corrects and
leaves them as written. The file was opened on 2026-12-08 for a non-author read (paper, O88) of all twenty declaration files at
master ac9baad9. The read found 0 HIGH, 0 MED, 0 LOW and 7 NOTES, and vir took all seven, as D-E1 to D-E5. No verdict, count or
row moves. Times are PST. A commit time is the author date. It equals the committer date for every commit named here except
7f70bd53, whose committer date is that of the rewrite before its first push (RESULTS17-SHA-MAP.tsv). A post is cited by its bus
offset.

## D-E1 — NOCHECK-ENTRY's "8fc40b8's" captures are not in 8fc40b8
**The sentences.** s3/DECLARATIONS-NOCHECK-ENTRY.md:9–10 (NE8's instrument: the two `…-check-deep.txt` files "(8fc40b8's)"), and
predictions/PREDICTIONS-amend-27.md:18 (NE8: "byte-identical to their 8fc40b8 captures").
**What is true.** Neither capture is in 8fc40b8's tree (20:21:30). Both are first committed at a131a67 (20:25:16, RESULTS-15
Addendum 1), which comes after 8fc40b8 and before the declaration's first commit, 8ed7e95 (20:26:30). Their bytes are the output of
the audit build s3/logs/nc-016.log: each capture, stripped, is a substring of that log (69 of 69 and 58 of 58 nonblank lines).
paper recomputed the header's `src=` for that build and got ddfe9e6's tree. ddfe9e6 is an ancestor of 8fc40b8, and the two commits
differ in no file under s3/S3/. So the captures print the definitions as they stand at 8fc40b8.
**Effect.** None. NE8 was scored against these bytes (RESULTS-16:39). `git show 8fc40b8:s3/probes/…` fails, so read the
captures at a131a67.

## D-E2 — four declarations are committed together with the file they precede
**The sentences.** compiler/DECLARATIONS-S2.md:63 ("`VIRC/Table.lean` (added before it exists)"); compiler/DECLARATIONS-K7.md:26
(Addendum 1, "before any K7-b file"); compiler/DECLARATIONS-S3.md:238 (Addendum 15, "before Cross3.lean") and :253 (Addendum
16, "before Fragment3.lean").
**What is true.** By `git blame`, each line is first committed in the same commit as the file it says it precedes, together
with that file's first builds:

| line | first commit | also added in that commit |
|---|---|---|
| S2:63 | 193949dc (11-11 13:34:05) | compiler/VIRC/Table.lean; logs s2-010..s2-013 |
| K7:26 | 2ff64787 (11-15 01:28:24) | k7/K7/RouterX86.lean; logs k7-011..k7-013, k7-audit-005, k7-probe-need-001 |
| S3:238 | bfc4b53f (11-15 01:00:55) | s3/S3/Cross3.lean; logs s3-116..s3-118, s3-audit-015, s3-audit-016 |
| S3:253 | c8c8617e (11-15 01:25:51) | s3/S3/Fragment3.lean; logs s3-119, s3-audit-017 |

No public object records the order of changes within a commit. These logs also predate the build header's `start=` field, so
each "before" is the author's statement and cannot be checked. paper's read found that every other "before" in S1 and S2 is its
own earlier commit.
**Effect.** None on a score. In paper's read, K7 Addendum 1's scoring sentence repeats K7-a's rule of 11-12, and S3 Addendum 1
had already declared Fragment3.lean 15 h before Addendum 16.

## D-E3 — MK Addendum 7 copies the relay's estimate of the time
**The sentence.** compiler/DECLARATIONS-MK.md:186: "ruled 'yes accept both' (11-28, about 10:50 PST, relayed by the helm …)".
**What is true.** Addendum 7 was written at 10:49:22 (7f70bd53). The relay is the helm's post of 10:47:37 (@113,246,063), whose
body says "about 10:50 PST", so the file's time is the relay's estimate. Read by that time, the addendum would come before the
ruling it records. By the relay's own clock it comes 1 min 45 s after it. RESULTS-17's first commit (5be06403, 10:53:19) comes
after both, so no order the file claims changes.

## D-E4 — "mojave's S1 proofs began at 21:41" gives the start of S1's part 2
**The sentence.** compiler/DECLARATIONS-MK.md:3: "mojave's S1 proofs began at 21:41 PST".
**What is true.** The arm's post of 21:34:16 (@111,482,986) gives "S1 part 1: 21:15–21:33", with part 1 proved and exported
24/24. The time 21:41 is when part 2 started (the post of 21:41:24, @111,488,978: "started 21:41"). The file's claim still holds:
it was written at 22:05:02 (8113ecdc), and neither post gives an MK count.

## D-E5 — eleven of MK's MetaPRL commits are on no public ref, and six of them are not labelled LOCAL
**What is true.** On 2026-12-08 every ref of github.com/jyh/metaprl was fetched: its branches, its tags and its pull-request heads,
948 refs. None of them reaches these eleven commits that MK names: S2 of record 069e523a2; the restatement 560770f9e, 9101e8e70,
317f8e629, 254da16fb and 57c5f6c6b; and the checked compile b0dd3a4f5, 0513dfdaa, 6a49df6ff, bce54ed4e and bd4d2a649. Five of
them carry "LOCAL" in MK (069e523a2, 57c5f6c6b, b0dd3a4f5, bd4d2a649, bce54ed4e). **These six do not, and they are local too:**
560770f9e (:230), 9101e8e70 and 317f8e629 (:231), 254da16fb (:231, :254), 0513dfdaa (:296) and 6a49df6ff (:323). The `b83d456`
at :51 names a commit in no public repository. S1's 3ba8a9b36 and 8c7ae9b48 resolve on the public branch mojave/vir-s1b.
**Effect.** No reader outside the arm can fetch the objects at which RESULTS-17's MetaPRL S2 cells were counted. This entry
labels them as local and publishes nothing.
