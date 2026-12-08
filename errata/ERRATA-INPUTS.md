# Errata to the frozen program inputs (`inputs/*.md`)

The inputs files are frozen and are never edited. Each entry below lists the sentences it corrects and leaves them as written.
The file was opened on 2026-12-08 for a non-author read (paper, O88) of the eight inputs files at master ac9baad9. The read found
0 HIGH, 0 MED, 1 LOW and 0 NOTES, and vir took the LOW as I-E1. It is the same class as ERRATA-PREDICTIONS P-E1. Times are PDT
on 2026-11-01, before the clocks fell back at 02:00. A commit time is the author date, which equals the committer date for every
commit named here. A post is cited by its bus offset.

## I-E1 — two writing times are later than the commits that carry them
**The sentences.** inputs/router-inputs.md:65 (I7, "added 2026-11-01 00:4x"), and inputs/program2-inputs.md:5 ("Written by vir
2026-11-01 02:1x, before either arm's first proof on program 2").
**What is true.** Both times are later than the commits that carry them. The order is the commit's.
- **I7** is first committed in cbd38b26 at 00:21:29, together with the Lean arm's L-IDX sources (not yet built), and announced at
  00:21:39 (@94,169,869). By commit, it precedes the Lean arm's green (RESULTS-1's first commit dd642cad, 00:35:10) and the
  MetaPRL arm's PROVED post (00:25:59, @94,175,331). **It does not precede the MetaPRL arm's proof commit:** public metaprl
  b26a2bd84 ("router_fuse (I4: U == F) COMPLETE") is at 00:21:20, 9 s earlier. The rule that I7 makes binding is that arm's own.
  Its post at 00:12:23 (@94,152,618) said, before any proof, that it would prove U ≡ F as a rewrite chain and record the
  case split as a shortcut. So the rule was stated before either arm's proof. Its commit came 9 s after the MetaPRL arm's proof
  commit, and 13 min 41 s before the Lean arm's green build.
- **program2-inputs.md** is first committed in a7cf800d at 00:46:24 and announced at 00:46:36 (@94,236,609). By commit, it
  precedes the MetaPRL arm's J5 proof (public metaprl 139797629 at 00:56:47; post at 00:58:21, @94,253,103) and RESULTS-2 (first
  commit e5f5ab12, 01:12:42). Read by its written time ("02:1x", in either reading of that night's repeated hour), it would
  follow both.
**Effect.** None on a score. Read the order from the commits above, not from the written times.
