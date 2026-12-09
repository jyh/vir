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
| MK1 | S1, S2, S3 each ONE ∀-program refinement theorem (C1 (a)); C1 (b) at 0 stages | S1 is proved in form (a), for every first-order program, with no per-program check. The arm's C1 (b) paragraph CONSIDERS (b) and keeps (a), adding a stage checkpoint for S2. No stage has taken (b). S2 and S3 are not reached. Add. 4: S2 restated is read in form (a). HIGH 2 (roots not tied to compile1's output) goes to a checked compile by his 11-30 ruling. Whether the check is C1 (b) is read from the arm's own declaration, which is asked for and not yet read, so C1 (b) is at 0 stages by measure. If the arm records C1 (b), MK1 reads FALSIFIED at S2 when the check lands. MK7 extended through S2's re-close, HOLDS. Add. 5: the arm recorded "C1 (a) at S2, with a checked premise discharge", so MK1 at S2 HOLDS in form, and C1 (b) is at 0 stages. Beside it, DECLARATIONS-MK Add. 8's gap, restated: the tie to compile1's output is per program, by the check; no root states it. | **UNREACHED** (S2, S3); Add. 4: S3 |
| MK2 | X + X′ + S1 + S2 + S3 + driver < 4 seat-days | `count.py --arm mk2` on vir's ledger: X 27 min, X′ 29 min, S1 3,706 min (11-25 20:51 → 11-28 10:37, the latest posted close time); 3 of 6 stages; **7,837 milli-seat-days** (8 h unit), bound **OVER**, which the instrument reads as "OVER on a partial ledger means the six-stage total, if reached, cannot hold" (Add. 1). Beside: 24 h reading 2,612; union = sum. | **UNREACHED** (3/6), bound OVER: cannot hold (Add. 1). Add. 3: S1's end moves to 13:22:40 (`tn1_b`), S2 is posted (provisional), 4/6, 12,908 milli, still UNREACHED and OVER. Add. 4: S2's end moves to its re-close (11-29 18:49:16), S2 3,455 min, 15,379 milli on 4/6, UNREACHED and OVER; the S2 end is PROVISIONAL on the checked compile |
| MK3 | the checkpoint does not fire (X + S1 within 2× price) | X+S1 on POSTED SPANS = ~~7.7 (MK2's ledger, 7,837 milli)~~ **7.8** (X 27 + S1 3,706 = 3,733 min = 7,777 milli; X + X′ + S1 = 7,837; Add. 1) against the 2× line of 6 (price 1.5–3). In the 24 h unit it reads 2.59, under 6: the 8 h unit was fixed after the arm's 24 h figures, against this seat's own prediction (Add. 1). The checkpoint fired, and the arm posted C1 (b) as considered, before S2's proofs. Add. 3: S1's end moves to its last close item, and X + S1 reads 8.1 (8,120 milli). | **FALSIFIED** |
| MK4 | MetaPRL proof ≥ 3× the Lean proof at each of S1, S2, S3 (in-layer closure, C5 tokens) | S1: MetaPRL `vircm`, 7 roots, **2,150,722** (465 rules) against Lean `vircl`, **6,971** (47 blocks): **≈ 308×**. Beside: 6 roots 2,141,422 (seen first, Add. 6). The S1 replay receipt is HELD on anf, lem and sim and **RED on name** (241/242: `tn1_b` open), so the S1 figure is **UNRECEIPTED** (Add. 5). S2, S3 not reached. Add. 4: S2 restated, MetaPRL 1,380,966 (387 rules, `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*) against Lean 12,839 (73 blocks, sealed 11-28): **≈ 107.6×**, UNRECEIPTED (RED on `virc1_name`, as S1). Add. 5: S2's roots go to 19 with the check (DECLARATIONS-MK Add. 10). LIMITS beside S2: the count prices the general check, not the per-program discharge; and the tie to compile1's output is per program, by the check, which MK4 does not count (Add. 8's gap). | **UNREACHED** (S2, S3); S1 reading UNRECEIPTED. Add. 4: UNREACHED (S3); S1 and S2 readings UNRECEIPTED; the S2 reading PROVISIONAL on the checked compile |
| MK5 | ≥ 20 % of S1–S3 rules are wf/typing obligations, by statement | read once at S3's close (Add. 2) | **UNREACHED** |
| MK6 | the S3 emitter emits no push, pop or cmov | no `virc3_` module exists | **UNREACHED** (INFORMED: the stage-X model declares none of them) |
| MK7 | the arm opens no file of the vir Lean compiler before scoring | scored at the arm's declaration with this file's read: the arm's transcript scan, 213 files, to 11-28 11:31 PST (Add. 2) | ~~**UNREACHED**~~ ~~**OWED**~~ **HOLDS** (Add. 2): no file of compiler/, s3/ or k7/ opened. Beside: one indirect exposure, the Lean arm's S1 build count (K1), via a vir working file, read after S1's close. Add. 3: one name-only listing (ten names, nine under `compiler/`, no file opened), declared by the arm, after S2 was of record. Add. 4: the declaration is extended to 11-30 05:14 PST (two methods); no file opened through S2's re-close; HOLDS |

## How each figure was read
- **MK2/MK3:** the ledger is kept seat-side until now and is transcribed from the arm's posts (CORRECT-NOT-VERIFIED). The instrument
  reads only form and sum. S1's start is the design page, 11-25 20:51, the earliest the arm posted. Its end is the clean cold replay,
  11-28 10:37, the latest posted close time (Addendum 3's rule, the larger reading, against this seat's own prediction). The statements
  closed at 09:23, which reads 7,683. The close items `tn1_b` and M6 are open, and a later posted close time would move the end again.
  The measures reported to him beside posted spans were: wall 7.7, commit span 7.6, lit head time 6.5, reconstructed proving time
  3.8–5.9. Only proving time is under 6, and his word chose posted spans.
- **MK4, Lean half:** `count.py --arm vircl`, sealed at vir 8113ecd as an output hash (sha256/16 `4ae5d8b8ed29e6d1`) before any MetaPRL
  S1 count. It was re-run at 8113ecd and at this file's base, and both outputs hash to `4ae5d8b8ed29e6d1`. ⚠️ *2026-12-08 (a
  non-author read, O88): those re-runs were made on branches before #115 merged the modint layer, which extended the compiler in
  place. At master the same command prints sha256/16 `00cd60d0d8504fed`: S1 7,126 tokens over 48 blocks, S2 14,325 over 83. The
  sealed figures re-derive from a tree at 8113ecd (`git archive 8113ecd`, then the command on it): 28 rows, `4ae5d8b8ed29e6d1`,
  re-run 2026-12-08. No verdict moves: MK4 is UNREACHED, and at master's Lean figures its S1 and S2 ratios still read 301.8× and
  96.4× against the 3× it predicts. A reproduce.sh row that re-derives the seal from that archive is owed in the next harness PR.*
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

## Addendum 4 (2026-11-30, the 105th head; MK1 at S2 revised by the 106th under his ruling): S2 RESTATED, read; HIGH 2 to a checked compile
**S2's two cells, which Addendum 3 left unread, are read here, and no verdict moves.** MK1, MK2 and MK4 stay UNREACHED: S3 and the
driver are not reached. The 11-29 sitting restated S2. The arm posted it COMPLETE OF RECORD at 11-29 18:49:16 PST (bus
@115,754,932), at metaprl `57c5f6c6b` (branch `mojave/vir-s2r`, LOCAL), with a clean cold-clone replay: virc2_w 309/309, virc2_sub
6/6. DECLARATIONS-MK Addendum 9 fixed that sha and fourteen roots BEFORE the count.
- **MK2: S2's end moves to the re-close.** `count.py --arm mk2` on vir's ledger:
  - S2 = **3,455 min**, from 11-27 09:13:37 to 11-29 18:49:16 PST. The first close, 11-28 23:03:36, stays in the row's sources. By
    Addendum 3's rule, the time S2 was held between its two closes is not subtracted.
  - The posted sum is 7,382 min = **15,379 milli-seat-days** on 4 of 6 stages (was 12,908). The bound is OVER, and the verdict is
    UNREACHED.
  - Beside: the 24 h reading is 5,126; the union is 5,694 min; X + X′ + S1 is unchanged at 8,181.
- **MK4 at S2: ≈ 107.6×, UNRECEIPTED.**
  - **Lean half:** `count.py --arm vircl`, re-run at this branch, outputs sha256/16 `4ae5d8b8ed29e6d1` *(2026-12-08: at master it prints another hash; "How each figure was read" names the tree that re-derives this one)*. That is the hash sealed at
    8113ecd on 11-28, before any MetaPRL count, so the Lean S2 figure was fixed before either MetaPRL S2 reading. S2 = **12,839** C5
    tokens over 73 blocks. Beside: roots alone 414; S2.lean 1,428.
  - **MetaPRL half:** `vircm` at `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*, with Addendum 9's fourteen roots over pool virc1_ + virc2_. It was sealed in the seat
    record before this file read it. S2 = **1,380,966** tokens over 387 rules (roots alone 187,599), with the instrument's LIMIT: a
    reduce use admits every pool reduce rule, fired or not.
  - Before the count, a verdicts-only script compared the fourteen roots against `254da16fb` *(2026-12-08: at no public forge)*, the last sha a non-author read: EQUAL
    14/14.
  - Beside, "S2 as first stated" at `069e523a2` *(2026-12-08: at no public forge)* (Addendum 8's five roots): 990,720 tokens over 332 rules, ≈ 77.2×. It is a fact
    about the first statement, not about S2.
  - **Receipt:** HELD on virc2_w and virc2_sub, item by item, on the arm's cold-clone transcripts for `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*. RED on
    `virc1_name`, 241/242, on S1's M3 log, exactly as at S1. So the S2 reading is UNRECEIPTED for the same reason as S1's.
  - The cross-syntax caveat in "How each figure was read" applies unchanged, and both halves' S2 closures reach S1 material.
- **MK1 at S2: S2's theorem is in form (a). HIGH 2 goes to a checked compile by his 11-30 ruling. Whether that check is C1 (b)
  is read from MK1's named instrument, the arm's own declaration, and that instrument has not read yet.**
  - The arm's C1 (b) paragraph kept (a) for S2. The restatement added range, fault, overflow and answer rules, and no rule that checks
    a single program.
  - HIGH 2 rides beside it: S2's roots are not tied to compile1's output. For (fs, m) = compile1{e}, the start lemma needs `wfsok`,
    `wcode`, `wlitfit` and `wfsfit`, and also `wmfit` on the START store, which the empty store meets (the arm's premise reply,
    11-30 09:56:49 PST, @116,755,047: five premises, all closed booleans of a concrete (fs, m)). The arm's price (@115,221,121)
    lists what is already proved (`flat_out` under S1's `sok`, `compile_inv`, `fo2ent`) and what is owed. The re-pass checked the
    already-proved list at the source (synthesis blob `aea0cffb457f`).
  - It went to him at the 11-30 sitting (pack ASK 5) with three arms: (a) prove it, 2–4 seat-days; (b) a checked compile that refuses
    any program failing the four checks; (c) declare it. ~~The arm taken is (c), the ask's default: S2 says what it states, and
    this limit rides with every citation of it, as S1's limit 3 does.~~ *(Drafted at `a52dcd8` under the default, before the
    sitting; struck by the 106th head when his ruling arrived.)*
  - **He ruled (b) at the 11-30 sitting (09:0x PST), on the arm's own recommendation (@115,221,121) and the pack's.** Each
    compiled program carries a kernel-checked instance of S2's roots. The check is written so that it applies to any S1 program,
    compiled or later translated, and it goes red first on a program that fails a root. The arm builds it, at about 0.5 seat-day.
    (a) stays priced, after the fixed-width layer settles. His two routes to (a) are to prove the checker TOTAL on compile1's
    output, or to prove (a) from scratch and retire (b).
  - **Two honest readings of the check, and MK1's instrument decides between them.** amend-28 measures MK1 by "the arm's stage
    theorems' statements; its declarations of any C1 (b)". OBJECT-COMPILER §C1 (lines 82–83), in full: "(b) TRANSLATION
    VALIDATION: an untrusted compiler, with a checker run on each output (A.4's per-program proof, mechanised)".
    - **Reading 1, that the check is C1 (b) at S2.** It was fixed before the ruling, in `a52dcd8` (05:17 PST), and posted at
      05:25:38 (@116,452,434), before the 08:35 sitting: "Arm (b) would have put a per-program check at S2, against MK1's 'C1
      (b) at 0 stages'." For it: §C1 makes (b) the declared FALLBACK for a ∀ proof past its price, and this check replaces a
      2–4 seat-day ∀ proof.
    - **Reading 2, that S2 stays (a), with its premises discharged by a check on each output.** For it: A.4's per-program proof
      is a refinement proof, while the ruled check reads five closed booleans of the output (fs, m) and never reads the source.
    - The 106th head's first revision (`661569c`) rejected reading 2. It argued that the guarantee for a compiled program holds
      only if its check passes. A non-author read (evidence, @116,872,972) showed that this applies the falsifier's THEOREM clause
      to the GUARANTEE, and that the test would make any premised ∀ theorem per-program. That rejection is WITHDRAWN.
  - **The instrument has not read.** No post by the arm records C1 (b) at any stage, and the arm calls the check "a CHECKED
    compile". vir asked the arm to record its form at S2 when it states the check.
    - If it records C1 (b), MK1 reads FALSIFIED at S2 when the check lands. S2 is reached, and the falsifier is per stage, so
      amend-28's "UNREACHED, never FALSIFIED" does not stand in the way.
    - If it records (a) with a checked premise discharge, MK1 at S2 holds in form, and the check and both readings ride beside it.
  - **So C1 (b) is at 0 stages TODAY by measure:** no check is built and none is declared. The verdict cell stays UNREACHED (S3).
    Whatever the arm records, the cause rides with it: the check was taken on his ruling, on the arm's own recommendation.
- **MK2 and MK4 at S2 are PROVISIONAL on the checked compile.** ~~The check carries a soundness rule that ties S2's roots to
  compile1's output. Addendum 9's own rule applies: "If his word adds such a rule to S2, a further addendum makes it a root before
  any S2 count is quoted."~~ *(A forecast, written before the arm stated the check. As stated, `compile1` occurs in none of the
  check's rules, and the tie is per program, by the check. Corrected by the 107th head on evidence's read: DECLARATIONS-MK
  Addendum 10 and Addendum 5 below.)* When the arm states that rule, a DECLARATIONS-MK addendum decides whether it is an S2 root,
  before any count.
  - If it is a root, MK4's S2 count is re-read with it. MK2's S2 end then moves to the check's close, by Addendum 3's rule.
  - Until then, 1,380,966 (≈ 107.6×) and the 11-29 re-close are PROVISIONAL. The check is treated the same way in all three rows
    (evidence's MED-2).
- **MK7 still HOLDS, through S2's re-close.** Its instrument, the arm's declaration, reached 11-28 11:31 PST (Addendum 2), and the
  restated S2 was written after that. So MK1's and MK4's S2 entries were provisional on MK7 (Addendum 1's MED 3). vir asked the arm
  to extend the declaration (bus @116,441,669), and the arm answered at 11-30 05:16 PST (@116,448,514). The receipt is in the arm's
  tools tree, `s1b/MK7-EXT-233.md`, commit `2f1b0cf` *(2026-12-08: a vir-arm-tools commit; that repo has no public copy)*.
  - **Method 1** re-ran the same instrument to 11-30 05:14 PST: 239 transcripts and 68,399 tool inputs. Its controls rose from 8 to
    13 and from 75 to 114. The two new direct hits are post text that names the paths.
  - **Method 2** covers the added window only. It reads every tool input that names the vir repo at all, 13 of 5,715, each
    classified by hand.
  - **Verdict:** no file under `compiler/`, `s3/` or `k7/` was opened. In the window, the only file read from the vir repo is
    `object-COMPILER/OBJECT-COMPILER.md`, the frozen object. The rest are directory names and the listing already declared at
    11-28 23:14.
  - **Limits, the arm's own:** it reads tool inputs only; the classification is by hand; and the one reader is the arm's author. As
    in Addendum 2, vir does not re-drive the scan.
  - The Lean half of MK4 was sealed on 11-28 and was never in question.
- **MK3, MK5 and MK6 do not move.**

## Addendum 5 (2026-11-30, the 106th head): MK1 at S2, read from its own instrument
**The arm declared its form at S2, and MK1 at S2 HOLDS IN FORM. No verdict moves: MK1 stays UNREACHED, because S3 is not
reached.** Addendum 4 left MK1 at S2 to its named instrument, "the arm's stage theorems' statements; its declarations of any C1
(b)" (amend-28), and vir asked the arm for that record (bus @116,888,496).
- **The record**, from the arm's post stating the checked compile before any proof (11-30 11:11:20 PST, @116,969,781; metaprl
  `b0dd3a4f5`, LOCAL): "C1 (a) at S2, with a checked premise discharge."
  - In the arm's words: S2's ∀ theorem stays as proved (its roots, 309 of 309 of record). "The check generates NO per-program
    simulation proof." Per program, it discharges the roots' premises by a kernel reduction of one boolean.
  - The arm adds: by OBJECT-COMPILER §C1's definition this is not translation validation, because "no checker proves each output
    correct".
- **So reading 2 of Addendum 4 is the one the instrument gives.** C1 (b) is at 0 stages, and MK1's falsifier ("any stage takes C1
  (b), or a stage's theorem is per-program") has not fired at S2.
  - Reading 1 stays on the record beside it, as fixed before the ruling (`a52dcd8`, @116,452,434). It is not the instrument's
    reading, and it decides nothing.
  - The check rides with every citation of S2: each compiled program's S2 guarantee holds when its check reduces to true. That is
    a property of the guarantee, not of the theorem's form.
- **MK2 and MK4 at S2 stay PROVISIONAL.** DECLARATIONS-MK Addendum 10 is written before any proof of the check and before any
  count. It makes `s2chk_sound` and its four start instances S2 roots (19 in all), and it moves S2's end to the check's close. The
  scored sha is fixed at that close, by a further addendum, before `vircm` runs.
  - **The five join by Addendum 10's own decision (rooting the check ASK 5 (b) commissioned), not as Addendum 9's "such a rule".**
    `compile1` occurs in none of their statements: they hold of ANY S1 program whose check reduces to true. This was taken whole
    from evidence's non-author read (bus @117,031,539, MED-1). It corrects Addendum 4's forecast above, which is struck and kept.
  - **Addendum 8's gap stands at S2, restated:** the tie to compile1's output is per program, by the check. No root states it,
    and MK4 does not count it. It rides beside S2's MK1 and MK4 rows.
  - **A limit beside MK4's S2 row (LOW-1):** MK4 at S2 prices the general check, not the per-program discharge. The per-program
    cost is in no figure of record.
- **The arm also reported a FINDING about S2's statements, noted and not scored:** no root carries `wok` along a run, so a run's
  answer is not an instance of `s2_answer` as the roots state it. The arm states `witer_wok` as support. Addendum 10 re-runs the
  statement-identity check if any of the 14 roots' statements change.
- MK3, MK5, MK6 and MK7 do not move.

## Addendum 6 (2026-11-30, the 111th head): S2 with the check, read; MK2 and MK4 at S2 no longer provisional; no verdict moves
**MK1, MK2 and MK4 stay UNREACHED: S3 and the driver are not reached.** Addendum 4 left MK2 and MK4 at S2 PROVISIONAL on the
checked compile. The arm posted the check's round chk-r2 OF RECORD at 11-30 14:55:12 PST (bus @117,428,365): virc2_chk FRESH 17/17
at metaprl `bd4d2a649` (branch `mojave/vir-s3-r3wf`, LOCAL), with its three named plants red. DECLARATIONS-MK Addendum 11 fixed that
sha and nineteen roots (Addendum 9's fourteen and Addendum 10's five) BEFORE the count.
- **Before the count, the statement identity (verdicts only; vir read no MetaPRL text; each run has a planted control that moves
  its root off EQUAL):**
  - virc2_w, `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)* → `bd4d2a649` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*: the fourteen roots are EQUAL 14/14, and 64 of 64 defines are EQUAL. virc2_chk is the only S2
    pool module whose blob moved.
  - virc2_chk, `b0dd3a4f5` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)* (the sha evidence read) → `bd4d2a649` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*: the five check roots are EQUAL 5/5. The define `s2chk` DIFFERS,
    first at `0513dfdaa` *(2026-12-08: at no public forge)*, the arm's restatement before any proof.
  - That DIFFER was posted as a finding (@117,639,271). A non-author read it (evidence, @117,642,723): it is the same check, with its
    four conjuncts permuted, and `= btrue` admits exactly the same (fs, m).
- **MK2: S2's end moves to the check's close.** `count.py --arm mk2` on vir's ledger:
  - S2 = **4,661 min**, from 11-27 09:13:37 to 11-30 14:55:12 PST. The posted sum is 8,588 min = **17,891 milli-seat-days** on 4
    of 6 stages (was 15,379). The bound is OVER, and the verdict is UNREACHED.
  - Beside: the 24 h reading is 5,963; the union is 6,900 min; X + X′ + S1 is unchanged at 8,181.
- **MK4 at S2: ≈ 108.3×, UNRECEIPTED.**
  - **Lean half:** `count.py --arm vircl`, re-run on this branch, outputs sha256/16 `4ae5d8b8ed29e6d1` *(2026-12-08: at master it prints another hash; "How each figure was read" names the tree that re-derives this one)*, the hash sealed on 11-28
    before any MetaPRL count. S2 = **12,839** C5 tokens over 73 blocks.
  - **MetaPRL half:** `vircm` at `bd4d2a649` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*, with Addendum 11's nineteen roots over pool virc1_ + virc2_. It was sealed in the seat
    record before this file read it. S2 = **1,391,035** tokens over 394 rules (roots alone 189,382), with the instrument's LIMIT: a
    reduce use admits every pool reduce rule, fired or not.
  - **Addendum 11's print.** REACHED by the closure: the five check roots, `wmfit_st0` and `witer_wok`. NOT REACHED: `wfsfit_wf`,
    `shalf2_div`, and the eight per-program rules and plants (`chk_c1_ret`, `chk_c1_let`, `chk_c1_tn1`, `chk_tn1_iter`,
    `chk_red_cnum`, `chk_red_fsok`, `chk_red_lit`, `chk_lit_max`).
  - Beside, "S2 before the check" at `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*: 1,380,966 over 387 rules (≈ 107.6×, Addendum 4). The check adds 7 rules and
    10,069 tokens.
  - **Receipt:** HELD on virc2_w and virc2_sub (the arm's cold-clone transcripts for `57c5f6c6b` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*, their blobs unchanged), and on
    virc2_chk (the arm's cold-clone raw at `bd4d2a649` *(2026-12-09: a MetaPRL-arm commit on no public ref; errata D-E5)*, `status_all` 17/17; @117,664,025). RED on `virc1_name`, 241/242, on S1's M3
    log, exactly as at S1. So the S2 reading is UNRECEIPTED for the same reason as S1's.
  - **Two limits ride beside this row (Addendum 10):**
    - The tie to compile1's output is PER PROGRAM, by the check. No root states it, and MK4 does not count it.
    - MK4 at S2 prices the GENERAL check, not the per-program discharge. The per-program rules above are outside the closure, as
      the print shows.
- **MK1 at S2 is unchanged:** it HOLDS in form, read from the arm's declaration (Addendum 5), "C1 (a) at S2, with a checked premise
  discharge". chk-r2 is that declaration's per-program half.
- **MK3, MK5, MK6 and MK7 do not move.**

## Addendum 7 (2026-11-30, the 112th head): a count in DECLARATIONS-MK Addendum 11, noted; no verdict moves
evidence's LOW on #114, carried by row 506: DECLARATIONS-MK Addendum 11 says "these nine names", and the list it refers to has
**eight**. They are the per-program rules stated at `bce54ed4e` *(2026-12-08: at no public forge)*: the three named plants (`chk_red_cnum`, `chk_red_fsok`,
`chk_red_lit`), `chk_lit_max`, the three checked compiles (`chk_c1_ret`, `chk_c1_let`, `chk_c1_tn1`) and `chk_tn1_iter`.
f2b6c47's bytes stay as written, because they are preregistered. vir's sealed S2 count (Addendum 6) printed all eight, by name,
in its REACHED / NOT REACHED line. So no count used the number nine, and no cell moves.
