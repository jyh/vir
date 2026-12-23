# O95 — the compiler, summarised (2026-11-15, the 80th vir head)

**What this file is:** one place for the compiler's scoreboard (amend-23 §K) and for the results proved beside it. It makes no
verdict of its own. Every §K cell is copied in short form from RESULTS-12 §K, which copies it from the record that scored it. Every
beside-result names its theorem, its file and its record. There is one arm, the Lean one: the MetaPRL arm builds neither the
compiler nor DEFLATE (amend-23's notes). *(Scoped by Addendum 1.)* The writer of the predictions is the builder of the arm.

**The compiler:** VIR (L2) source → S1 (IR) → S2 (word machine) → S3 (x86-64 over x86lean). Composed end to end as
`S3.compile_x86`. Each stage is one ∀-program refinement theorem. Every Lean build runs through `saltbuild.sh`, is judged by its
`saltbuild EXIT=` line, and every audited theorem's axioms are within {propext, Classical.choice, Quot.sound}.

## §K — the verdicts (copied; full cells and sources in RESULTS-12 §K)

| id | prediction (short) | verdict |
|---|---|---|
| K1 | 40 < S1 builds ≤ 80 | **FALSIFIED (low)**: S1 = 9 |
| K2 | each stage one ∀-program theorem, no translation validation | **HOLDS** for S1, S2, S3 (composed: `compile_x86`) |
| K3 | the driver theorem names no program | **HOLDS** on the prediction's falsifier (non-author read, RESULTS-12 Add. 6); the tool's FALSIFIED on S3.* / VIRBridge.Live is an instrument finding beside it |
| K4 | emitted instructions ⊆ §3 ∪ {imul, setcc, jo} | **FALSIFIED**: push, pop, cmovle (all T-exact in x86lean COVERAGE) |
| K5 | OVF unreachable for DEFLATE's step, no per-input premise | **HOLDS** (`deflate_noovf`; strengthened by `deflate_noovf_loaded`) |
| K6 | 0 per-program layout lemmas | **HOLDS** on its declared population |
| K7 | ⚠️ [E-C4](errata/ERRATA-COMPILER.md): conjunct (2)'s machine clause is untied as stated, to be re-read *(re-read and restated tied, 2026-12-08: RESULTS-12 Add. 9)* · the compiled router reproduces A.4's five exits, and carries the L3 triple to the machine, no router lemma | **HOLDS**, both conjuncts (RESULTS-12 Add. 6): the five exits (non-author read); the triple in partial-correctness form at every capability base p, `router_triple_x86_p` (RESULTS-12 Add. 8; `router_triple_x86` is its p = 0 instance), OVF and RES as stated disjuncts *(2026-12-08: cited as the tied form, `K7.router_triple_x86_tied_p`, R4's post-state in the machine's memory at DONE, with `router_triple_x86_p` beside it as the declared test; a non-author kernel probe proves the declared test from the tied form; RESULTS-12 Add. 9)* |

## Beside the scoreboard: proved, router- or program-specific, and NOT scores

None of these moves a §K verdict. Each is a lemma about a particular program, so by K7's own rule (DECLARATIONS-K7 Add. 3) it sits
beside K7, never inside it.

| result | theorem (file) | what it says | limit, stated | record |
|---|---|---|---|---|
| OVF for every router world | `K7.router_inR`, `exit_code_all` (k7/K7/RouterAll.lean) | F's SrcInRange on every 87-cell world whose wire cells hold bytes, so OVF is excluded at the machine for every such world, not only at the five witnesses | finishing runs only (partial correctness) | DECLARATIONS-K7 Add. 4; k7/STAGE-K7.md |
| R4 at the machine | ⚠️ premises: Addendum 1 · `K7.router_R4_x86` (k7/K7/RouterR4.lean) | TOTAL correctness on R4's premises (sender, topic < 4): the machine returns DONE and every one of the 87 cells holds R4's post-state | outside R4's premises the source run sticks at an out-of-region load; no DONE is claimed there | DECLARATIONS-K7 Add. 5; k7/STAGE-K7.md |
| the router served k times | ⚠️ vacuous as stated ([E-C2](errata/ERRATA-COMPILER.md)): `K7.router_served_x86S` carries it; its premises and the one-frame reading: Addendum 1 · `K7.router_served_x86` (k7/K7/RouterDriver.lean) | for every k, the driver loop returns to its head after k compiled router calls, memory related to the k-th source store; no call ends in OVF, RES or FAULT | ENV/STACK room for F's main and the driver's S3 premises are premises | DECLARATIONS-K7 Add. 6; k7/STAGE-K7.md |
| DEFLATE at the machine | ⚠️ vacuous as stated ([E-C2](errata/ERRATA-COMPILER.md)): `K7.deflate_x86_NS` carries it · `K7.deflate_x86_N` (k7/K7/DeflateX86N.lean) | for every k steps of DEFLATE's iteration, the machine reaches its loop head with memory related to the k-th store, OR it has exited with RES; **OVF excluded** | **RES is NOT excluded** (4 table functions, all with non-tail calls; no static bound; empirical depth 10 is not a proof). A proof is a K5-scale campaign outside amend-23, posted as a fork (default: leave it a limit) *(2026-12-19: no longer so; `K7.deflate_x86_room` excludes RES, Addendum 5)* | DECLARATIONS-DRIVER Add. 7–9; k7/STAGE-K7.md |
| generic driver steps | ⚠️ vacuous as stated ([E-C2](errata/ERRATA-COMPILER.md)): `S3.drv_iter_NS` and `K7.drv_iter_DS` carry them; Addendum 1 · `S3.drv_iter_N` (s3/S3/DriverN.lean), `K7.drv_iter_D` (k7/K7/DriverD.lean) | one driver iteration with OVF excluded (exit RES only); for an empty table, no exit at all | K3's tool reads them FALSIFIED on S3.* only, the same reading as `driver_x86`, under K3's open fork *(2026-12-07: that fork is closed: K3 HOLDS on its falsifier by the non-author read, RESULTS-12 Addendum 6)* | compiler/STAGE-S3.md; k7/STAGE-K7.md |

⚠️ *2026-12-07: three rows above cite theorems that errata/ERRATA-COMPILER.md E-C2 declares VACUOUS as stated; their containment forms carry the claims. Addendum 1 at the end of this file corrects the rows' premises and limits after a non-author read.*

## After §K: proved programs without index checks (option (iv), his 11-25 word)

| result | theorem (file) | what it says | record |
|---|---|---|---|
| no index checks for a proved program | ⚠️ [E-C4](errata/ERRATA-COMPILER.md): untied as stated; tied, `S3.compile_x86_proved_tied` (s3/S3/TiedProved.lean); the clause form: Addendum 1 · `S3.compile_x86_proved` (s3/S3/Proved.lean) | under NC-P′ (every L2 triple supplies it), the UNCHECKED lowering `lower3u` matches every finishing run and n-step prefix; no FAULT clause | RESULTS-15 (+ Addendum 1, non-author CONCUR) |
| one eager check for an external caller | ⚠️ [E-C4](errata/ERRATA-COMPILER.md): untied as stated; tied, `S3.compile_entry_run_tied` (s3/S3/TiedProved.lean) and `K7.router_entry_tied` (k7/K7/RouterTiedProved.lean); the decider's premise and the CONCUR: Addendum 1 · `S3.compile_entry`, `S3.compile_entry_run` (s3/S3/Entry.lean); `K7.router_entry` (k7/K7/RouterEntry.lean) | a checked, read-only decider runs first; a rejecting or exiting decider leaves the machine at XF with every live cell unchanged; an accepting one enters the unchecked program, matched as `compile_x86_provedS` states | RESULTS-16 (+ Addendum 1, non-author CONCUR) |

⚠️ *2026-12-07: both rows' clause form is `compile_x86`'s, untied as stated (errata/ERRATA-COMPILER.md E-C4); Addendum 1. 2026-12-21: E-C4 is closed; the tied forms that the rows name are proved beside them.*

## Open, and whose

- ~~**K3 and K7 non-author reads:** the helm's to route.~~ DONE 11-15 by paper (RESULTS-12 Add. 6): K3 HOLDS, K7 conjunct (2) was uncovered and is now proved, D7 HOLDS. D7's byte-type reading is retired by `safety_bytes` and
  `correct_bytes` (deflate/VIRDeflate/Bytes.lean, no premise on the input bytes; RESULTS-12 Add. 7; non-author read by paper; merged in #82).
- ~~**RES for DEFLATE at the machine:** the fork is posted. The default is (B): it stays a stated limit.~~ DONE 2026-12-19: `K7.deflate_x86_room` excludes RES when ENV has room for 41 words and STACK for 10 frames (Addendum 5).
- **Findings of the compiler stage:** DECLARATIONS-S3 Addendum 11 (the declared `app` code miscompiled; fixed before any claim
  covered it) and K4's instruction list (push, pop and cmovcc missing). Both are in RESULTS-12 Addendum 1.

## Runs (C6, logged)

Counted by `cat <dir>/logs/*.log | grep -h 'saltbuild EXIT=' | sort | uniq -c` at the commit that adds this file: see RESULTS-12
Addenda 1–5 for each count and the commit it was taken at. Several unlogged or source-less probe runs are stated in k7/STAGE-K7.md.

## Addendum 1 (2026-12-07, the 241st vir head): a non-author read's corrections (O88), as routes

The rows above are not edited. This addendum corrects them, and each corrected row carries a route here.
- **Header, "one arm".** That is true of amend-23's scope only. A MetaPRL compiler arm, option (iii) of amend-28, began on
  2026-11-25 and is scored separately in RESULTS-17.
- **R4 at the machine.** `router_R4_x86` also takes the 87-cell world and the wire premise (every wire cell a byte). Its docstring
  says "for EVERY W87 world with the wire premise".
- **The router served k times.** Read `K7.router_served_x86S` (k7/K7/DriverKS.lean); the original is vacuous as stated (errata/ERRATA-COMPILER.md
  E-C2). Its premise `RInv σ` is R4's premises (sender, topic < 4), the wire premise and the 87-cell world, and the driver's S3
  premises hold with lower3's code CONTAINED in the program. The k calls run on ONE frame: no caller writes between them, so
  every call reads the header present at the start. That answers the n-call question for its count, not for a caller that
  writes new frames between calls.
- **DEFLATE at the machine.** Read `K7.deflate_x86_NS` (k7/K7/DriverKS.lean); the original is vacuous as stated (E-C2). The row's
  statement and its RES limit stand for the S form.
- **Generic driver steps.** Read `S3.drv_iter_NS` (s3/S3/DriverS.lean) and `K7.drv_iter_DS` (k7/K7/DriverKS.lean); the originals are
  vacuous as stated (E-C2). The empty-table step also needs ENV and STACK room for the step's main code. K3's tool read the
  originals. E-C2 re-read K3 on `driver_x86S` (unchanged), and not on these two.
- **No index checks for a proved program.** `compile_x86_proved` has `compile_x86`'s clause form, less clause (2): in each clause
  the machine is R3-related to some word state W′ (for a finishing run, W′ is DONE with its words related to the value, or OVF;
  for n source steps, the machine has run at least n steps, or W′ is OVF), or the machine is in RES with `ResWhy` at a reached
  word state. There is no FAULT clause. As stated, W′ is not tied to the word run, as `compile_x86`'s is not
  (errata/ERRATA-COMPILER.md E-C4). *(2026-12-21: `S3.compile_x86_proved_tied` ties it; E-C4 is closed.)*
- **K7 (§K).** Conjunct (2)'s theorem, `router_triple_x86`, puts R4's post-state on the source run's final store, and its
  machine clause is `compile_x86`'s untied form, so as stated the post-state is not carried to the machine's memory
  (errata/ERRATA-COMPILER.md E-C4). The verdict is to be re-read; this addendum does not move it. *(2026-12-08: re-read; it HOLDS, and cites
  `K7.router_triple_x86_tied_p`, which carries the post-state to the machine's memory where the machine ends DONE. RESULTS-12 Addendum 9.)*
- **One eager check.** RESULTS-16's non-author read landed as CONCUR in its Addendum 1, after this file's last edit, so the row's
  "owed" is stale. The decider must be proved SOUND for its program (`compile_entry`'s premise; the decider and its soundness are
  written per program), and a decider that neither finishes nor faults has no machine statement (RESULTS-16). The accepted run's
  clauses are `compile_x86_provedS`'s, untied as stated (E-C4). *(2026-12-08: `S3.compile_x86_provedS_tied` and `S3.compile_entry_run_tied` tie them.)*

## Addendum 2 (2026-12-19): stage S4 for DEFLATE, tested and not proved
The compiler's object lists a last stage, S4: bytes from an assembler, decoded with XED and compared with the S3 `Program`, then run.
It has now been done for DEFLATE (`s4/RESULTS-S4-DEFLATE.md`). The bytes decode to the program's instructions, 14,173 of 14,173. Run
on an x86-64 processor (AMD EPYC 7763, a GitHub Actions runner) and under Rosetta 2, they give zlib 1.4's verdict and bytes on 313
of 313 streams. This is a test beside the theorems, not a new one.

## Addendum 3 (2026-12-19): stage S4 for the router, tested and not proved
The same stage, for the program the compiler was built for (`s4/RESULTS-S4-ROUTER.md`). The compiled router is 731 instructions, and
651 without its index checks. Both decode exactly. On 1,165 test worlds the router's status and all 87 memory cells equal the Lean
source run's, and the unchecked one's on the 941 worlds its theorem covers. One thing to know before using it: RES, the out-of-room
exit, can come back after the sender's token is taken and the accept code is written. No cell can be trusted unless the status is DONE.

## Addendum 4 (2026-12-19): limits of stage S4 removed
- **The router's theorem holds at the test's own addresses** (`s4/RESULTS-S4-ROUTER-AT.md`). Where the Lean oracle of the test says DONE,
  the x86 model is proved to return DONE with the oracle's 87 cells, and where it says FAULT, FAULT: 1,104 of the 1,165 worlds. For the
  other 61, expected OVF, the model is proved to return OVF or the source's status. The processor and the C loader stay outside the proof.
- **Master's compiler emits the same bytes** (`s4/RESULTS-S4-MASTER.md`). The theorems are about the compiler at 859bce8b. At 2e1bf2ec the
  router, the router without index checks and DEFLATE come out byte-equal.
- **DEFLATE's theorem is stated whole, at the test's own addresses** (`s4/RESULTS-S4-DEFLATE-AT.md`). For every input and output limit below 2^32 bytes, with at most 65,520 bytes of ENV and from 16 to 65,528 of STACK, the x86
  model is proved to reach the loop head with the answer of the DEFLATE specification in memory, or to leave the loop with RES, the out-of-room
  status, which is not excluded *(later the same day: excluded, given room; Addendum 5)*. A script shows that the start state the C file builds is the theorem's, in all 626 runs of the test.
- **The router's test takes every branch that an input can turn** (`s4/RESULTS-S4-ROUTER-COVER.md`): 54 of its 97 conditional jumps go both ways, with
  192 more worlds and the runs with less room. For the other 43 the page says why no input turns them; nine of those reasons are arguments.
- **The router's test starts where the theorem does** (`s4/RESULTS-S4-ROUTER-START.md`): a script compares the C file's registers and memory with the
  theorem's start state in all 1,357 worlds and 220 runs with less room, and names each of nine wrong ones.
- **DEFLATE's test takes every branch of its source that an input can turn** (`s4/RESULTS-S4-DEFLATE-COVER.md`). Its 313 streams could not tell the program
  from 14 others that differ at one jump, and never reached 47 more; and 25 of the 137 constants in its tables could be wrong unseen. With 177 more streams, 103 of the 105
  `if`s go both ways, and the page says why no input turns the other two. Every wrong constant is seen, and every wrong program that a stream
  reaches but five that give the right answers (two of the five by a check, three by argument: CS6 of that record); 39 of the 304 are reached by no stream. No error was found in the program: it agrees with zlib and with the Lean specification on all 177.

## Addendum 5 (2026-12-19): given 328 and 192 bytes of its two stacks, the compiled DEFLATE never runs out of room
`K7.deflate_x86_room` (k7/K7/DeflateRoom.lean) is `deflate_x86_NS` without its RES alternative, when ENV has room for 41 words and STACK for 10
frames. At the test's addresses (`S4D.deflate_room` and `S4D.never_out`, s4/DeflateAt.lean): for every input and output limit below 2^32 bytes, with at least 328
bytes of ENV and 192 of STACK (and at most 65,520 and 65,528), the x86 model comes back to the loop head with the answer of the DEFLATE specification in memory, as late as one
asks, and it is never at the loop's exit. So OVF, FAULT and RES are all excluded. The row "DEFLATE at the machine" above judged this a campaign;
it needed one bound on one call, because the program calls a function in one of its 28 modes only. Page: `s4/RESULTS-S4-DEFLATE-ROOM.md`.

## Addendum 6 (2026-12-19): a gunzip that uses the proved machine code
`s4/vgunzip.py` decompresses a real gzip file with the committed DEFLATE image (`s4/RESULTS-S4-GUNZIP.md`). On 413 test files it gives what `gzip` gives, and it
refuses 75 of 75 damaged ones. It is not a proved gunzip: the header, the CRC-32, the script and the C file around the image are ordinary code.

## Addendum 7 (2026-12-19): the theorems hold at this tree's compiler too
`k7/` pins the compiler at 859bce8b. `km/` requires the nine packages that these proofs use by path and elaborates the same files over `compiler/`, `l2/` and `s3/` as they are:
DEFLATE's and the router's theorems at the test's addresses, with no file edited (`s4/RESULTS-S4-MASTER-THEOREMS.md`).

## Addendum 8 (2026-12-19): a running time for the compiled DEFLATE
`S4D.deflate_time_phases` (s4/DeflateAt.lean), under the premises of Addendum 5: the specification's answer is in memory within 2,048 · 4,320 + 1,035 · (4,096 · (8 n + OUTMAX) + 2)
steps of the x86 model, for n bytes of input and a limit of OUTMAX bytes of output. So the time grows no faster than the sizes. The price of a turn of the program's loop is
close, real turns reach 96 % of it; the number of turns is a bound from the proof that the program stops, and it is loose: at least 53.7 times the turns counted on 980 runs, and
39.29 times on a stream that was made to be bad. In instructions the bound is at least 27.9 times the count on the 980 runs and 81 times on that stream. Of the simulation
lemmas of `s3/` up to the lemma of one step, 16 had built their step count and then said "for some n"; a script copied 15 of them with the count kept. Page:
`s4/RESULTS-S4-DEFLATE-TIME.md`.

## Addendum 9 (2026-12-19): a running time for the compiled router
`S4At.router_back` (s4/RouterAt.lean): at the test's addresses and under the premises of `router_at`, a call of the compiled checked router is back within 684 instructions of the
x86 model, whatever the message and the tables are. `S4At.router_time`: where the source run returns a value or faults, with the status that `router_at` gives, and on DONE its 87 cells. The lemmas of Addendum 8 name no
program, so this took one run of Lean after the cost was known; `router_back` is a non-author reader's proof (#173). The number is
close: the longest of the test's 1,357 checked runs takes 661 instructions, by an interpreter that leaves the same record as the processor. For the unchecked router the same
number is proved where the test's oracle says DONE and the sender and the topic are in [0, 4), and it is loose, 589 at most on the 936 runs where that holds (of 941 in range,
5 end OVF), because the proved price of a step does not know that the checks are gone. Page: `s4/RESULTS-S4-ROUTER-TIME.md`.
