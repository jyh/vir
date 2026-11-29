# RESULTS-17 — the MetaPRL compiler arm, option (iii), scored at its checkpoint (PREDICTIONS-amend-28 MK1–MK7)

Scored 2026-11-28 by the 97th vir head. amend-28's scoring rule: "at the arm's S3 + driver close, or at its checkpoint, whichever comes
first … A row whose stage is not reached is UNREACHED, never FALSIFIED." The checkpoint came first. By his word (11-28, "yes accept
both"; DECLARATIONS-MK Addendum 7), the governing measure is POSTED SPANS. On that measure X+S1 is over twice its price, so the
checkpoint FIRED. The arm posted its C1 (b) paragraph before S2's proofs, which is the firing vir's declared reading takes as the
trigger. **S1 is closed for its statements on 11-28, and of record from its clean cold-clone replay (10:37 PST).** S2, S3 and the
driver are not reached. The writer is also the builder of the predictions and the instruments. Every figure below is read from an
instrument's output, named in its row. **A non-author read of this file is ~~OWED~~ DONE (evidence, CONCUR on all seven verdicts):
Addendum 1 takes its four findings, and the cells marked "Add. 1" carry them. Addendum 2 scores MK7 from the arm's declaration.**

## The object scored
- **The arm's S1**, at metaprl `3ba8a9b36` (DECLARATIONS-MK Addenda 5–6): `s1_iter`, `s1_step`, `s1_stop`, `s1_start`, `s1_terminal`,
  `flat_out` and `compile_inv`, over the pool `virc1_{anf,lem,name,sim}`.
- **vir's Fable refuter pass on the close** (four read-only readers on git objects) found that these statements are the plan's S1, and
  that the identity compiler fails them as a set. It names three limits, carried below:
  1. `flat_out` has a premise, `sok`, that `fo2` does not supply;
  2. `s1_iter` alone does not exclude the identity;
  3. the table's first-orderness lives only in `compile_inv`, now a root.
- **The cold-clone replay** (the arm's M3, walk m3c) reproduces the grounded counts of record in a fresh clone: anf 55/55, lem 85/85,
  sim 149/149, name 241/242, with 0 rules differing. The open pin `tn1_b` is off the path.

## Scores
| id | prediction (short) | reading | verdict |
|---|---|---|---|
| MK1 | S1, S2, S3 each ONE ∀-program refinement theorem (C1 (a)); C1 (b) at 0 stages | S1 is proved in form (a), for every first-order program, with no per-program check. The arm's C1 (b) paragraph CONSIDERS (b) and keeps (a), adding a stage checkpoint for S2. No stage has taken (b). S2 and S3 are not reached. | **UNREACHED** (S2, S3) |
| MK2 | X + X′ + S1 + S2 + S3 + driver < 4 seat-days | `count.py --arm mk2` on vir's ledger: X 27 min, X′ 29 min, S1 3,706 min (11-25 20:51 → 11-28 10:37, the latest posted close time); 3 of 6 stages; **7,837 milli-seat-days** (8 h unit), bound **OVER**, which the instrument reads as "OVER on a partial ledger means the six-stage total, if reached, cannot hold" (Add. 1). Beside: 24 h reading 2,612; union = sum. | **UNREACHED** (3/6), bound OVER: cannot hold (Add. 1). Add. 3: S1's end moves to 13:22:40 (`tn1_b`), S2 is posted (provisional), 4/6, 12,908 milli, still UNREACHED and OVER |
| MK3 | the checkpoint does not fire (X + S1 within 2× price) | X+S1 on POSTED SPANS = ~~7.7 (MK2's ledger, 7,837 milli)~~ **7.8** (X 27 + S1 3,706 = 3,733 min = 7,777 milli; X + X′ + S1 = 7,837; Add. 1) against the 2× line of 6 (price 1.5–3). In the 24 h unit it reads 2.59, under 6: the 8 h unit was fixed after the arm's 24 h figures, against this seat's own prediction (Add. 1). The checkpoint fired, and the arm posted C1 (b) as considered, before S2's proofs. Add. 3: S1's end moves to its last close item, and X + S1 reads 8.1 (8,120 milli). | **FALSIFIED** |
| MK4 | MetaPRL proof ≥ 3× the Lean proof at each of S1, S2, S3 (in-layer closure, C5 tokens) | S1: MetaPRL `vircm`, 7 roots, **2,150,722** (465 rules) against Lean `vircl`, **6,971** (47 blocks): **≈ 308×**. Beside: 6 roots 2,141,422 (seen first, Add. 6). The S1 replay receipt is HELD on anf, lem and sim and **RED on name** (241/242: `tn1_b` open), so the S1 figure is **UNRECEIPTED** (Add. 5). S2, S3 not reached. | **UNREACHED** (S2, S3); S1 reading UNRECEIPTED |
| MK5 | ≥ 20 % of S1–S3 rules are wf/typing obligations, by statement | read once at S3's close (Add. 2) | **UNREACHED** |
| MK6 | the S3 emitter emits no push, pop or cmov | no `virc3_` module exists | **UNREACHED** (INFORMED: the stage-X model declares none of them) |
| MK7 | the arm opens no file of the vir Lean compiler before scoring | scored at the arm's declaration with this file's read: the arm's transcript scan, 213 files, to 11-28 11:31 PST (Add. 2) | ~~**UNREACHED**~~ ~~**OWED**~~ **HOLDS** (Add. 2): no file of compiler/, s3/ or k7/ opened. Beside: one indirect exposure, the Lean arm's S1 build count (K1), via a vir working file, read after S1's close. Add. 3: one name-only listing (ten names, nine under `compiler/`, no file opened), declared by the arm, after S2 was of record |

## How each figure was read
- **MK2/MK3:** the ledger is kept seat-side until now and is transcribed from the arm's posts (CORRECT-NOT-VERIFIED). The instrument
  reads only form and sum. S1's start is the design page, 11-25 20:51, the earliest the arm posted. Its end is the clean cold replay,
  11-28 10:37, the latest posted close time (Addendum 3's rule, the larger reading, against this seat's own prediction). The statements
  closed at 09:23, which reads 7,683. The close items `tn1_b` and M6 are open, and a later posted close time would move the end again.
  The measures reported to him beside posted spans were: wall 7.7, commit span 7.6, lit head time 6.5, reconstructed proving time
  3.8–5.9. Only proving time is under 6, and his word chose posted spans.
- **MK4, Lean half:** `count.py --arm vircl`, sealed at vir 8113ecd as an output hash (sha256/16 `4ae5d8b8ed29e6d1`) before any MetaPRL
  S1 count. It was re-run at 8113ecd and at this file's base, and both outputs hash to `4ae5d8b8ed29e6d1`.
- **MK4, MetaPRL half:** `count.py --arm vircm` on `git archive 3ba8a9b36 theories/vir`, with roots per Addendum 6 and
  `VIR_MK4M_REPLAY` = the arm's M3 status logs, one per pool module. LIMIT, printed by the instrument: "a reduce use admits every pool
  reduce rule, fired or not (an upper bound)". The two halves count different objects in different syntaxes: Lean source tokens of a
  proof-closure against MetaPRL stored-derivation tokens. MK4 was written knowing that (amend-28, L5's prior ratio), and the ratio is
  reported, not interpreted.

## The findings
- **The checkpoint's measure was undeclared until his word.** Addendum 2 fixed the unit, not the measure. vir's refuter D read four
  measure families, three over the line. His ruling (posted spans) is now Addendum 7.
- **vir's Addendum 5 omitted a premise it had read** (`flat_out`'s `sok`). The refuter pass found it, and Addendum 6 names it.
- **The arm's first two cold replays read DIFFERS.** The arm traced both to its cache-handling method, not to S1. Its third walk (m3c)
  reproduces the record. It declares one limit itself: no planted cache shows the mechanism a second way.

## What this does NOT claim
- No verdict on S2, S3 or the driver, and no verdict on the arms. MK4's S1 ratio is UNRECEIPTED and compares counts across two syntaxes.
- MK1's (a) holds only at S1, so far. The arm keeps (a) for S2 under its new stage checkpoint.
- Nothing about whether option (iii) should continue: that is his.

## Addendum 1 (2026-11-28, the 98th head): the non-author read, and what it changed in the cells
**evidence, non-author read of this file at d215f37 (bus 11-28 11:08:03): CONCUR on all seven verdicts by amend-28's rule.** MK3 is
the only FALSIFIED, and its stage (the checkpoint) is reached; every other row's stage is not. Re-driven there on `git archive`, not
read: MK4's Lean half (`count.py --arm vircl` at d215f37 and at 8113ecd, both outputs sha256/16 `4ae5d8b8ed29e6d1`: 28 rows, S1 6,971
tokens, 47 blocks) and MK2 (`count.py --arm mk2` on the ledger: 27 / 29 / 3,706 min, 3 of 6 stages, 7,837 milli, bound OVER, 24 h
2,612), both EQUAL to this file. The ledger's times match the arm's posts, and 2,150,722 / 6,971 = 308.5. **Its limits:** the
MetaPRL half (`vircm`) was not re-driven, as it needs metaprl `3ba8a9b36` and the arm's replay logs. Addenda 5–6 were read only where
this file cites them. The arm's C1 (b) paragraph was not read, only this file's account of it.

Its four findings, each taken. No verdict moved except MK7's label, and each change is marked "Add. 1" in its cell.
- **MED 1 (MK2), taken.** "Bound OVER" dropped what the instrument prints beside it: *"OVER on a partial ledger means the six-stage
  total, if reached, cannot hold"*. Posted durations only add, and 3,762 min already exceed the 1,920 of 4 seat-days. So MK2 can no
  longer come true on its primary measure. The verdict stays UNREACHED, because amend-28's rule binds it (3 of 6 stages). But
  UNREACHED alone reads as live, and that reading favours the prediction's author. The cell now quotes the instrument.
- **MED 2 (MK3: the unit), taken.** The 8 h seat-day was fixed by DECLARATIONS-MK Addendum 2 on 11-27, AFTER the arm had posted its
  X+S1a figures in a 24 h unit, and Addendum 2 says so ("a disclosure, not a blind declaration"). In the 24 h unit, X+S1 is
  3,733 / 1,440 = 2.59. That is under the line of 6, and the checkpoint would not fire. The choice ran AGAINST this seat's own
  prediction, since MK3 predicted no firing. The 8 h seat-day is also the unit the price 1.5–3 is written in (the arm's 11-16 price
  brief). Those are the two reasons it stands. His word (Addendum 7) chose the measure, posted spans. It did not choose the unit.
- **MED 3 (MK7), taken.** MK7 is a measurement owed, not a stage unreached. Its scoring moment is this file. Its instrument, the
  arm's declaration, has not been read. It is now labelled **OWED**, and the declaration is asked of the arm on the bus with this
  addendum. Until it is read, the blind entries of MK1, MK4 and MK5 are provisional. amend-28's falsifier scores the affected rows
  INFORMED if the arm opened a file of `compiler/`, `s3/` or `k7/` before this scoring.
- **LOW 4 (MK3: the population), taken, and widened by this head.** MK3's text is X + S1. That is 27 + 3,706 = 3,733 min =
  **7,777 milli (≈ 7.8)**. The cell's 7,837 is X + X′ + S1 (the instrument's own `MK2.beside.XtoS1.milli` line). In checking this,
  the 98th head found a second slip: the cell's "7.7" was not this file's ledger. It was the checkpoint page's posted-span reading,
  which ended S1 at the statements' close, 09:23 (X + X′ + S1 = 7,683; X + S1 there = 7,622). This file ends S1 at 10:37, by
  Addendum 3's latest-posted-close rule. Every reading is over 6, so the verdict does not move.

## Addendum 2 (2026-11-28, the 98th head): MK7 scored from the arm's declaration, HOLDS
**The instrument is the arm's declaration** (amend-28 MK7), asked on the bus with Addendum 1 and answered by mojave (bus 11-28
11:34:02). It was read from the transcripts, not from memory. The scan covers every transcript of every mojave head and subagent in
the three account directories that hold the arm's project: 213 files and 61,022 tool calls, from the arm's first head (10-27) to 11-28
11:31 PST. That is after this file's scoring commits (d215f37 at 10:53, Addendum 1 at 11:12). The scan reads the input of every tool
call, against the vir paths and the forge's tree, blob and raw URLs into them. Its controls read 8 and 75. A second axis is a raw
literal grep of all 213 files, with every hit classed by hand.
- **compiler/: no file opened.** There were two name-only touches. One was a glob into `compiler/` that matched nothing (11-28 10:48
  PST, guessing where the object file lives). The other was a listing of vir's top-level directories (11-27).
- **s3/: no.** **k7/: no.**
- **⇒ MK7 HOLDS.** The blind entries of MK1, MK4 and MK5 are no longer provisional on MK7.
- **Indirect exposure, declared by the arm and printed here because it bears on blindness.** At about 10:47 PST on 11-28, the arm read
  a vir working file outside this repository, the S1-close refuter's reader D. That file quotes the Lean arm's S1 build count and its counting rule
  (`compiler/STAGE-S1.md` lines 26–29, RESULTS-12's K1: S1 = 9 builds, 13 `s1-*` logs). This is not a read of a file of `compiler/`,
  so MK7's letter is met. What it carried is a cost figure. It carried no proof text, and the same figures were already outside MK7's
  three directories, in RESULTS-12 and in amend-28's own "what was known". It came after S1's statements closed (09:23) and after S1
  was of record (10:37), so no S1 reading here can have used it. A vir working file carried Lean-arm content into the arm's reading. That
  is vir's to prevent. From here, a vir working file the arm may read quotes no file of `compiler/`, `s3/` or `k7/`; it cites the
  public RESULTS file instead.
- **Limits, the arm's own.** A head run from another working directory would sit in another project directory, which was not searched
  (the arm's loop always starts it in its own). The scan stops at 11:31 PST. **Not re-driven by vir:** a re-drive would put the
  Lean arm's owner inside the MetaPRL arm's transcripts, which is the very read the design forbids. So the scan's own output (in the
  arm's tools tree) is the receipt.

## Note on shas (2026-11-28, the 98th head, before the first push)
This file and its addenda cite the branch's local shas from before one rewrite: two references to private queues in DECLARATIONS-MK
Addendum 5 were reworded to role words. `RESULTS17-SHA-MAP.tsv` maps each old sha to its public sha. No byte of this file changed in
the rewrite, so the non-author read's object (d215f37) and its public sha hold the same RESULTS-17.md.

## Addendum 3 (2026-11-28, the 99th head): S1's end moves to its last close item; S2's posted span; a name-only exposure
**Figures move and verdicts do not, as the scoring rule (Addendum 1) says they cannot.** By Addendum 3's ledger rule (DECLARATIONS-MK),
a stage's end is the LATEST time the arm posts for its close. The arm's last S1 close item, the pin `tn1_b`, was posted PROVED at
13:22:40 PST on 11-28 (bus @113,575,501). That proof is `virc1_name` FRESH check_all 242/242 at metaprl `6288619a0` (branch
`mojave/vir-m6`, LOCAL). M6 was posted earlier, at 12:22:48 (@113,483,955), so it does not govern. S1's sha of record stays
`3ba8a9b36`. vir's ledger row for S1 now ends at 13:22:40, and `count.py --arm mk2` re-reads it:
- **S1 = 3,871 min** (was 3,706). X + S1 = 3,898 min = **8,120 milli-seat-days** in the 8 h unit (was 7,777). X + X′ + S1 = 3,927 min
  = 8,181 milli (was 7,837). In the 24 h unit, X + S1 reads 2.71 (was 2.59).
- **MK3 stays FALSIFIED:** 8.1 against the 2× line of 6.
- **MK2 stays UNREACHED, with the bound OVER.** S2 now has a posted span, so 4 of 6 stages are posted:
  - its start is the post announcing the S2 design page, 11-27 09:13:37 PST (@112,196,832);
  - its end is the clean cold-clone replay of THEOREM S2, 11-28 23:03:36 PST (@114,201,137), later than THEOREM S2 OF RECORD
    (23:00:16, @114,192,484);
  - S2 = 2,269 min, and the posted sum is 6,196 min = **12,908 milli**. The union, with S2's overlap counted once, is 4,508 min.
  - S2's row is PROVISIONAL. A non-author refuter pass over S2 is running (ordered on the bus @114,204,888), and an arm fix posted
    for it would move S2's end.
- **MK4's S1 receipt stays UNRECEIPTED.** `tn1_b` is proved on `vir-m6`, not at S1's sha of record, so `virc1_name` at `3ba8a9b36`
  still reads 241/242. A receipt at another sha needs the arm to declare that sha as S1's.
- **S2's own cells (MK1 at S2, MK4 at S2) are not read here.** They wait for the refuter pass, as the helm reads S2: "of record,
  refuter running".
- **MK7 stays HOLDS, and a name-only exposure is printed beside it.** The arm declared it within the hour (bus @114,213,371, 11-28
  23:14 PST). One command, run in vir's working checkout while looking for the plan's file, listed ten file NAMES, nine of them under
  `compiler/`. It opened no file and printed no contents. MK7's letter is "opens no file", and that is met. Two of the names list stage
  declarations by title, and that knowledge is now with the arm. This came after S1's close and after S2 was of record, so no reading
  here can have used it.
