# E-C4 (2) at K7: results against k7/EC4-TIED-PREDICTIONS.md

The predictions were committed alone (dff12596) before any file they name existed. Every build below ran through
`../saltbuild.sh` at P1 on this project's pins (s3, compiler, l3, k5 at 859bce8) and is judged by its `saltbuild EXIT=` line;
errors are counted in both orders. Logs: k7/logs/row897-*.log.

| | predicted | measured | |
|---|---|---|---|
| T1 the copy | TiedK EXIT=0, 0 errors, 2 axiom lines standard | row897-tiedk-001: EXIT=0, 0 errors; compile_x86_tied and compile_x86_noovf on [propext, Classical.choice, Quot.sound]; file_sha256 7889a970e9ae2265 = the generator's | HOLDS |
| T2 the router theorems | EXIT=0 within ≤ 2 builds, 3 axiom lines standard, no name beyond compile_x86_tied and the originals' | row897-routertied-001: EXIT=0 at the first build, 0 errors, 3 lines standard; each proof is its original's with one name changed (the generator's counted replacement) | HOLDS |
| T3 the statement | clause (1): R4's post on σ′ AND a reached DONE state with `Layout σ′ scaleLay ∧ MemRel scaleLay σ′ m′`; OVF reached; RES with ResWhy | as predicted; each statement checked against compile_x86_tied's instantiation by `exact` | HOLDS |
| T4 the witness | at σZ and RZ every premise discharged; the MAIN side; OVF refuted by running the machine, RES by resWhy_false; EXIT=0 within ≤ 3 builds | row897-wit-001: EXIT=0 at its first build, 0 errors; wT, mach_ret_done, wT_main standard. The machine is at ret0 unstopped once, at step 70, with DONE, and stopped from 71 (witprobe-002). 3 builds, at the bound | HOLDS, with a slip: witprobe-001 was red (EXIT=1, a docstring before `#eval`, a parse error), its own prediction FALSE; regenerated (b840d2f3) |
| T5 the red | EXIT=1, errors only at router_x86_tied and router_triple_x86_tied_p; sites pinned :52 and :85 | row897-red-001: EXIT=1, exactly 2 errors, :52:2 and :85:14, each on `MemRel scaleLay σ m′` against σ′; none at router_triple_x86_tied | HOLDS |
| T6 the cost | 5 to 8 logged builds | 6 (tiedk 1, routertied 1, witprobe 2, wit 1, red 1); row897-pin-001 (the k7 default target and the pinned imports, first built on this machine, 2,056 s) not counted | HOLDS |

6 of 6 HOLD. What these do not decide: K7's second conjunct is not re-scored here (RESULTS-12 Addendum 9).

**A non-author read (2026-12-08), two NOTES taken; no score moves.**
- NOTE 1, one R4 branch: T4's witness covers the short-input branch only. From σZ the CODE cell after one call is 1
  (`K7.RW.hcode1`, by `rfl`: postF's last branch), so `wT_main` exercises that branch of R4's post-state; the other branches
  have no witness here (as for the untied router witness in k7/probes/RouterWit.lean).
- NOTE 2, what the red shows: T5's two errors are a "Type mismatch" (:52) and an "Application type mismatch" (:85). They show
  that the moved statement is not what the proof gives, so the proof is checked against the statement as written; they do not
  show the initial-store form false. k7/tools/mk_routertiedred.py's docstring said "false as stated" and gains the same note.
